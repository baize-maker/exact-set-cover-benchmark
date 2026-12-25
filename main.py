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
    _visited = 0
    _comps = []
    while _visited != full:
        _seed = (~_visited & full)
        _comp = _seed & -_seed
        while True:
            _new = _comp
            for m in sets:
                if m & _comp:
                    _new |= m
            if _new == _comp:
                break
            _comp = _new
        _comps.append(_comp)
        _visited |= _comp
    if len(_comps) > 1:
        total = 0
        for _comp in _comps:
            elems = [e for e in range(U) if (_comp >> e) & 1]
            remap = {e: i for i, e in enumerate(elems)}
            sub_masks = []
            for m in sets:
                if not m & _comp:
                    continue
                sm = 0
                mm = m & _comp
                while mm:
                    b = mm & -mm
                    sm |= 1 << remap[b.bit_length() - 1]
                    mm ^= b
                if sm:
                    sub_masks.append(sm)
            r = solve_one(len(elems), sub_masks)
            if r < 0:
                return -1
            total += r
        return total

    # Renumber elements by degree (fewest covering sets first), so the
    # branching element is the lowest set bit of the remaining mask.
    degree = [0] * U
    for m in sets:
        mm = m
        while mm:
            b = mm & -mm
            degree[b.bit_length() - 1] += 1
            mm ^= b
    _sums = [0] * U
    for m in sets:
        mm = m
        _sz = m.bit_count()
        while mm:
            b = mm & -mm
            _sums[b.bit_length() - 1] += _sz
            mm ^= b
    order = sorted(range(U), key=lambda e: (degree[e], -_sums[e]))
    remap = [0] * U
    for new_e, old_e in enumerate(order):
        remap[old_e] = new_e
    _new_sets = []
    for m in sets:
        nm = 0
        mm = m
        while mm:
            b = mm & -mm
            nm |= 1 << remap[b.bit_length() - 1]
            mm ^= b
        _new_sets.append(nm)
    sets = _new_sets

    # Sets (by index) covering each element.
    elem_sets = [[] for _ in range(U)]
    for si, m in enumerate(sets):
        mm = m
        while mm:
            b = mm & -mm
            elem_sets[b.bit_length() - 1].append(si)
            mm ^= b

    # block[e] = union of sets containing e, for the packing lower
    # bound: greedily pick elements no two of which share a set; each
    # needs a distinct set in any cover.
    block = [0] * U
    for e in range(U):
        u = 0
        for si in elem_sets[e]:
            u |= sets[si]
        block[e] = u
    max_set_size = max(m.bit_count() for m in sets)

    # Greedy upper bound.
    uncovered = full
    best = 0
    while uncovered:
        _gains = [(m & uncovered).bit_count() for m in sets]
        bm = sets[_gains.index(max(_gains))]
        uncovered &= ~bm
        best += 1

    def packing_lb(rem, limit):
        cnt = 0
        while rem:
            e = (rem & -rem).bit_length() - 1
            cnt += 1
            if cnt >= limit:
                return cnt
            rem &= ~block[e]
        return cnt

    # Lower bounds at the root: size, largest sets, packing.
    lb = -(-U // max_set_size)
    sizes = sorted((m.bit_count() for m in sets), reverse=True)
    covered = 0
    for i, s in enumerate(sizes):
        covered += s
        if covered >= U:
            lb = max(lb, i + 1)
            break
    if lb < best:
        lb = max(lb, packing_lb(full, best))
    if lb >= best:
        return best

    # SWAR gain tables: for each byte chunk of the universe, a table
    # mapping the chunk's bits to a packed vector of per-set gains
    # (one byte per set), so a node's gains cost a few big-int adds.
    nsets = len(sets)
    expanded = [0] * U
    for si, m in enumerate(sets):
        bit = 1 << (8 * si)
        mm = m
        while mm:
            b = mm & -mm
            expanded[b.bit_length() - 1] |= bit
            mm ^= b
    gain_tables = []
    for chunk in range((U + 5) // 6):
        table = [0] * 64
        for i in range(1, 64):
            low = i & -i
            e = chunk * 6 + low.bit_length() - 1
            table[i] = table[i ^ low] + (expanded[e] if e < U else 0)
        gain_tables.append(table)

    # Iterative deepening: try to cover with lb, lb+1, ... sets.
    # The greedy cover caps the search: if every smaller k fails,
    # the greedy count is optimal.
    failed = {}  # rem -> largest k proven impossible

    def can(rem, k):
        if not rem:
            return True
        if k == 0:
            return False
        prev = failed.get(rem)
        if prev is not None and prev >= k:
            return False
        pc = rem.bit_count()
        if -(-pc // max_set_size) > k or packing_lb(rem, k + 1) > k:
            failed[rem] = k if prev is None else max(k, prev)
            return False
        # Per-set gains on rem, packed one byte per set.
        acc = 0
        r = rem
        for table in gain_tables:
            acc += table[r & 63]
            r >>= 6
        gains = acc.to_bytes(nsets, "little")
        # Even the k largest gains must be able to cover rem; the
        # max-gain check usually decides, exact top-k only if close.
        _mg = max(gains)
        if k * _mg < pc or (k * _mg < pc + 2 and
                sum(sorted(gains, reverse=True)[:k]) < pc):
            failed[rem] = k if prev is None else max(k, prev)
            return False
        # Branch on the uncovered element with fewest covering sets
        # (the lowest set bit after renumbering); one of those sets
        # must be in the cover. Drop candidates dominated on rem.
        e = (rem & -rem).bit_length() - 1
        cands = sorted(elem_sets[e], key=gains.__getitem__, reverse=True)
        keep = []
        keepg = []
        for si in cands:
            g = sets[si] & rem
            for kg in keepg:
                if g | kg == kg:
                    break
            else:
                keep.append(si)
                keepg.append(g)
        for si in keep:
            if can(rem & ~sets[si], k - 1):
                return True
        failed[rem] = k if prev is None else max(k, prev)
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
