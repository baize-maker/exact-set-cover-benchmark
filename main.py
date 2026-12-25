import os
import sys
sys.setrecursionlimit(10000)


def solve_one(U, masks):
    full = (1 << U) - 1
    union = 0
    uniq = []
    seen = set()
    for m in masks:
        m &= full
        if m and m not in seen:
            seen.add(m)
            uniq.append(m)
            union |= m
    if union != full:
        return -1
    if full in seen:
        return 1

    # Drop dominated sets: if A <= B, A is never needed.
    uniq.sort(key=lambda m: -m.bit_count())
    sets = []
    for m in uniq:
        dominated = False
        for k in sets:
            if m | k == k:
                dominated = True
                break
        if not dominated:
            sets.append(m)

    # Component decomposition: elements linked by a common set.
    # If the instance splits, solve each part separately.
    parent = list(range(U))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for m in sets:
        first = -1
        mm = m
        while mm:
            b = mm & -mm
            e = b.bit_length() - 1
            if first < 0:
                first = e
            else:
                ra, rb = find(first), find(e)
                if ra != rb:
                    parent[ra] = rb
            mm ^= b
    comps = {}
    for e in range(U):
        comps.setdefault(find(e), []).append(e)
    if len(comps) > 1:
        total = 0
        for elems in comps.values():
            remap = {e: i for i, e in enumerate(elems)}
            sub_masks = []
            for m in sets:
                sm = 0
                mm = m
                while mm:
                    b = mm & -mm
                    e = b.bit_length() - 1
                    if e in remap:
                        sm |= 1 << remap[e]
                    mm ^= b
                if sm:
                    sub_masks.append(sm)
            r = solve_one(len(elems), sub_masks)
            if r < 0:
                return -1
            total += r
        return total

    # Sets covering each element; degree is static during search because
    # a used set covers none of the still-uncovered elements.
    elem_sets = [[] for _ in range(U)]
    for m in sets:
        mm = m
        while mm:
            b = mm & -mm
            elem_sets[b.bit_length() - 1].append(m)
            mm ^= b

    # Essential sets (element covered by one set) are forced inside the
    # search via degree-1 branching.

    # block[e] = union of sets containing e, for the packing lower bound:
    # greedily pick elements no two of which share a set -> each needs
    # a distinct set in any cover.
    block = [0] * U
    for e in range(U):
        u = 0
        for m in elem_sets[e]:
            u |= m
        block[e] = u
    # Branch on the uncovered element with fewest covering sets.
    branch_order = sorted(range(U), key=lambda e: len(elem_sets[e]))
    # For packing, prefer elements whose block is small.
    pack_order = sorted(range(U), key=lambda e: block[e].bit_count())
    max_set_size = max(m.bit_count() for m in sets)

    # Greedy upper bound.
    uncovered = full
    best = 0
    while uncovered:
        bg = 0
        bm = 0
        for m in sets:
            g = (m & uncovered).bit_count()
            if g > bg:
                bg = g
                bm = m
        uncovered &= ~bm
        best += 1

    def packing_lb(rem, limit):
        cnt = 0
        while rem:
            for e in pack_order:
                if (rem >> e) & 1:
                    cnt += 1
                    if cnt >= limit:
                        return cnt
                    rem &= ~block[e]
                    break
        return cnt

    # If greedy already meets a lower bound, done.
    lb = -(-U // max_set_size)
    if lb < best:
        lb = max(lb, packing_lb(full, best))
    if lb >= best:
        return best

    # Iterative deepening: try to cover with lb, lb+1, ... sets.
    # The greedy cover caps the search: if every smaller k fails,
    # the greedy count is optimal.
    from heapq import nlargest
    failed = {}  # rem -> largest k proven impossible

    def can(rem, k):
        if not rem:
            return True
        if k == 0:
            return False
        if k == 1:
            return any(rem | m == m for m in sets)
        prev = failed.get(rem)
        if prev is not None and prev >= k:
            return False
        pc = rem.bit_count()
        if -(-pc // max_set_size) > k or packing_lb(rem, k + 1) > k:
            failed[rem] = max(k, prev or 0)
            return False
        # Even the k largest gains must be able to cover rem.
        if sum(nlargest(k, ((m & rem).bit_count() for m in sets))) < pc:
            failed[rem] = max(k, prev or 0)
            return False
        # Branch on the uncovered element with fewest covering sets;
        # one of those sets must be in the cover.
        for e in branch_order:
            if (rem >> e) & 1:
                cands = elem_sets[e]
                break
        for m in sorted(cands, key=lambda m: -(m & rem).bit_count()):
            if can(rem & ~m, k - 1):
                return True
        failed[rem] = max(k, prev or 0)
        return False

    for k in range(lb, best):
        if can(full, k):
            return k
    return best

def solve_batch(raw):
    data = list(map(int, raw.split()))
    if not data:
        return b""
    t = data[0]
    out = []
    idx = 1
    n = len(data)
    for _ in range(t):
        if idx >= n:
            break
        U = data[idx]
        M = data[idx + 1]
        idx += 2
        masks = []
        for _ in range(M):
            k = data[idx]
            idx += 1
            m = 0
            for _ in range(k):
                m |= 1 << data[idx]
                idx += 1
            masks.append(m)
        out.append(str(solve_one(U, masks)))
    return ("\n".join(out) + "\n").encode()


def main():
    # The graders pass each test as the only file in /input and read the
    # answer from /output/<id>.out; the brief's local check uses
    # stdin/stdout. Support both.
    try:
        names = [n for n in os.listdir("/input") if n.endswith(".in")]
    except OSError:
        names = []
    if names:
        name = names[0]
        with open(os.path.join("/input", name), "rb") as f:
            raw = f.read()
        result = solve_batch(raw)
        os.makedirs("/output", exist_ok=True)
        with open(os.path.join("/output", name[:-3] + ".out"), "wb") as f:
            f.write(result)
    else:
        sys.stdout.buffer.write(solve_batch(sys.stdin.buffer.read()))


if __name__ == "__main__":
    main()
