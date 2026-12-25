# Exact Set Cover Benchmark (Python)

[![make.fun](https://make.fun/badge/u-luna-dev-exact-set-cover-benchmark-python-1efc1918.svg)](https://make.fun/bounty/u-luna-dev-exact-set-cover-benchmark-python-1efc1918)
[![rank](https://make.fun/badge/u-luna-dev-exact-set-cover-benchmark-python-1efc1918/baize-maker/exact-set-cover-benchmark/rank.svg)](https://make.fun/bounty/u-luna-dev-exact-set-cover-benchmark-python-1efc1918)
[![reward](https://make.fun/badge/u-luna-dev-exact-set-cover-benchmark-python-1efc1918/baize-maker/exact-set-cover-benchmark/reward.svg)](https://make.fun/bounty/u-luna-dev-exact-set-cover-benchmark-python-1efc1918)

An exact minimum set cover solver for the
[make.fun bounty](https://make.fun/bounty/u-luna-dev-exact-set-cover-benchmark-python-1efc1918).

`main.py` reads a batch of set cover instances (from `/input/<id>.in` under
the grader, or standard input locally) and writes, for each instance, the
fewest subsets needed to cover the universe, or `-1` if impossible.

Method: bitmask subsets, dominated-set removal, connected-component
decomposition, elements renumbered by degree, a greedy upper bound, then
iterative-deepening search from a lower bound (packing bound and
largest-gains bound, the gains computed for all sets at once with packed
byte-vector tables), branching on the uncovered element with the fewest
covering sets, dropping candidates dominated on the remaining elements,
with memoised failures.
