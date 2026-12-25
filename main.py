import os
import sys
sys.setrecursionlimit(10000)
BITS=[1<<_i for _i in range(64)]
CHUNK_POS=[]
for _c in range(7):
    CHUNK_POS.append([tuple(_c*6+_j for _j in range(6) if (_i>>_j)&1) for _i in range(64)])
SCALE=2520
PACK=1
CACHE=0
ROUNDS=1
CANDORD="slack"
SECOND=0
MG_MAP=0
GATE_PC=0
DEEP_NONE=0
ASC_MG_MAX=99
BLOCKED=1
SECOND_PC=0
CHUNK=6
TIE_REV=0
BRANCH_MG=0
PE_FIRST=0
BLOCKED_INIT=1
MG_SORT=0
BUCKET=0
FINDVALS=0
BI_INDEX=0
EARLYCOVER=1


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
    _sums = [0] * U
    for m in sets:
        mm = m
        _sz = m.bit_count()
        while mm:
            b = mm & -mm
            _e = b.bit_length() - 1
            degree[_e] += 1
            _sums[_e] += _sz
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
    set_elems = []
    for si, m in enumerate(sets):
        bit = 1 << (8 * si)
        el = []
        mm = m
        while mm:
            b = mm & -mm
            _e = b.bit_length() - 1
            el.append(_e)
            expanded[_e] |= bit
            mm ^= b
        set_elems.append(el)
    gain_tables = []
    for chunk in range((U + CHUNK - 1) // CHUNK):
        table = [0] * (1 << CHUNK)
        for i in range(1, 1 << CHUNK):
            low = i & -i
            e = chunk * CHUNK + low.bit_length() - 1
            table[i] = table[i ^ low] + (expanded[e] if e < U else 0)
        gain_tables.append(table)

    # Iterative deepening: try to cover with lb, lb+1, ... sets.
    # The greedy cover caps the search: if every smaller k fails,
    # the greedy count is optimal.
    failed = {}
    _inv840 = [0] + [SCALE // v for v in range(1, 65)]
    _cache = {}

    def can(rem, k, _sets=sets, _es=elem_sets, _se=set_elems, _block=block, _gt=gain_tables, _inv=_inv840, _failed=failed, _nsets=nsets, _mss=max_set_size, _U=U):
        if not rem:
            return True
        if k == 0:
            return False
        prev = _failed.get(rem)
        if prev is not None and prev >= k:
            return False
        pc = rem.bit_count()
        if -(-pc // _mss) > k:
            _failed[rem] = k if prev is None or k > prev else prev
            return False
        acc = 0
        r = rem
        for table in _gt:
            acc += table[r & ((1 << CHUNK) - 1)]
            r >>= CHUNK
        gains = acc.to_bytes(_nsets, "little")
        _klim = k * SCALE
        _wsum = None
        _loads = None
        _wsum2 = None
        _loads2 = None
        if pc >= GATE_PC or not DEEP_NONE:
            _elems = []
            _r = rem
            for _tab in CHUNK_POS:
                _elems.extend(_tab[_r & 63])
                _r >>= 6
            _mg = [0] * _U
            _maxgain = max(gains)
            if EARLYCOVER and _maxgain == pc:
                return True
            if MG_SORT:
                _unassigned = rem
                for _pos in sorted(range(_nsets), key=gains.__getitem__, reverse=True):
                    if not _unassigned:
                        break
                    _v = gains[_pos]
                    if not _v:
                        break
                    for _e in _se[_pos]:
                        if _unassigned & BITS[_e]:
                            _mg[_e] = _v
                    _unassigned &= ~_sets[_pos]
            elif MG_MAP:
                _gget = gains.__getitem__
                for _e in _elems:
                    _mg[_e] = max(map(_gget, _es[_e]))
            else:
                _unassigned = rem
                _v = _maxgain
                _vals = sorted(set(gains), reverse=True) if FINDVALS else None
                _vi = 0
                while _unassigned and _v:
                    _pos = gains.find(_v)
                    while _pos >= 0 and _unassigned:
                        for _e in _se[_pos]:
                            if _unassigned & BITS[_e]:
                                _mg[_e] = _v
                        _unassigned &= ~_sets[_pos]
                        _pos = gains.find(_v, _pos + 1)
                    _v -= 1
            if BUCKET:
                _buckets = [[] for _ in range(_maxgain + 1)]
                for _e in _elems:
                    _buckets[_mg[_e]].append(_e)
                _order = []
                for _b in _buckets:
                    _order.extend(_b)
            elif TIE_REV:
                _order = sorted(_elems[::-1], key=_mg.__getitem__)
            else:
                _order = sorted(_elems, key=_mg.__getitem__)
            if PACK:
                _pe_len = 0
                _pe_mg = 0
                _pe = [] if PE_FIRST else None
                _pr = rem
                for _e in _order:
                    if _pe_len > k:
                        break
                    if _pr & BITS[_e]:
                        _pe_len += 1
                        _pe_mg += _mg[_e]
                        if PE_FIRST:
                            _pe.append(_e)
                        _pr &= ~_block[_e]
                if _pe_len > k or _pe_mg + (k - _pe_len) * _maxgain < pc:
                    _failed[rem] = k if prev is None or k > prev else prev
                    return False
            _loads = [0] * _nsets
            _wsum = 0
            for _e in _elems:
                _we = _inv[_mg[_e]]
                _wsum += _we
                for _si in _es[_e]:
                    _loads[_si] += _we
            if _wsum > _klim:
                _failed[rem] = k if prev is None or k > prev else prev
                return False
            if PE_FIRST and PACK:
                _peset = set(_pe)
                _order = _pe + [_e for _e in _order if _e not in _peset]
            if pc >= GATE_PC:
                _blocked = [0] * _U if BLOCKED else None
                if BLOCKED_INIT and BI_INDEX:
                    _si = -1
                    while True:
                        try:
                            _si = _loads.index(SCALE, _si + 1)
                        except ValueError:
                            break
                        for _x in _se[_si]:
                            _blocked[_x] = 1
                elif BLOCKED_INIT:
                    for _si in range(_nsets):
                        if _loads[_si] == SCALE:
                            for _x in _se[_si]:
                                _blocked[_x] = 1
                for _e in _order:
                    if _mg[_e] > ASC_MG_MAX:
                        break
                    if BLOCKED and _blocked[_e]:
                        continue
                    _delta = SCALE - max(map(_loads.__getitem__, _es[_e]))
                    if _delta > 0:
                        _wsum += _delta
                        if _wsum > _klim:
                            _failed[rem] = k if prev is None or k > prev else prev
                            return False
                        for _si in _es[_e]:
                            _loads[_si] += _delta
                            if BLOCKED and _loads[_si] == SCALE:
                                for _x in _se[_si]:
                                    _blocked[_x] = 1
                if SECOND_PC and pc >= SECOND_PC:
                    _loads2 = [0] * _nsets
                    _wsum2 = 0
                    for _e in _elems:
                        _we = _inv[_mg[_e]]
                        _wsum2 += _we
                        for _si in _es[_e]:
                            _loads2[_si] += _we
                    for _e in _elems:
                        _delta = SCALE - max(map(_loads2.__getitem__, _es[_e]))
                        if _delta > 0:
                            _wsum2 += _delta
                            if _wsum2 > _klim:
                                _failed[rem] = k if prev is None or k > prev else prev
                                return False
                            for _si in _es[_e]:
                                _loads2[_si] += _delta
        e = _order[0] if BRANCH_MG else (rem & -rem).bit_length() - 1
        if CANDORD == "slack" and _loads is not None:
            cands = sorted(_es[e], key=_loads.__getitem__, reverse=True)
        elif CANDORD == "none":
            cands = _es[e]
        else:
            cands = sorted(_es[e], key=gains.__getitem__, reverse=True)
        keep = []
        keepg = []
        for si in cands:
            g = _sets[si] & rem
            for kg in keepg:
                if g | kg == kg:
                    break
            else:
                keep.append(si)
                keepg.append(g)
        for si in keep:
            if _loads is not None and _wsum + SCALE - _loads[si] > _klim:
                continue
            if _loads2 is not None and _wsum2 + SCALE - _loads2[si] > _klim:
                continue
            if can(rem & ~_sets[si], k - 1):
                return True
        _failed[rem] = k if prev is None or k > prev else prev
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
