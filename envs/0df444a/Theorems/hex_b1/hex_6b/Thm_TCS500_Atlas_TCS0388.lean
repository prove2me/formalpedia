-- Prove2me | Theorems.hex_b1.hex_6b.Thm_TCS500_Atlas_TCS0388
-- name    : TCS500.Atlas.TCS0388
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:56.95958+00:00
-- url     : https://prove2.me/theorems/b16be69e-4b88-55f2-9e94-e9e8c6330385
-- title:
--   Sorting \(X + Y\) (TCS-0388)
-- statement:
--   Does there exist a uniform deterministic real-RAM algorithm A and a constant C such that, for every integer $n\ge 2$ and every $X=(x_{1},\ldots ,x_{n}), Y=(y_{1},\ldots ,y_{n})\in \mathbb{R} ^{n}, A$ outputs a permutation $((i_{1},j_{1}),\ldots ,(i_{n^{2}},j_{n^{2}}))$ of $[n]\times [n]$ satisfying $x_{i_{r}}+y_{j_{r}}\le x_{i_{r+1}}+y_{j_{r+1}}$ for $1\le r<n^{2}$, in at most $Cn^{2}$ unit-cost operations?
--
--   The input consists of n and the 2n exact real numbers in random-access arrays; no sortedness, distinctness, integrality or magnitude bound is promised. All $n^{2}$ index pairs must occur once in the output, including pairs with equal sums. Ties may appear in any order. A real RAM has exact real registers and cells, supporting copy, addition, subtraction, multiplication, division by nonzero reals and comparisons at unit cost. A fixed finite program may use rational constants, with no advice depending on n. It also has integer registers and cells of $b=d\lceil \log _{2}(n+2)\rceil$ bits for some fixed integer $d\ge 3$ chosen with the algorithm. Integer instructions are copy, comparison, branching, addition, subtraction and multiplication modulo $2^{b}$, quotient and remainder with nonzero divisor, bitwise Boolean operations, and logical shifts; shifts by at least b return zero. Integer addresses access individual real or integer cells, and each read or write costs one operation. Integer-to-real conversion is permitted, but real-to-integer conversion, floor on reals, extraction of their bits and arbitrary-precision integer operations are not primitives. Memory starts empty apart from the input and fixed program constants; all preprocessing, table construction, address computation and output writes are charged. The algorithm must halt correctly on every input and uses no randomness. Constants C and d are independent of n and of the real values. This is the quadratic-time real-RAM version explicitly asked in the cited necklace paper and identified as the main target in TOPP. Indexed multiset output resolves possible equal sums; allowing repeated input entries does not change the target, since repetitions can be grouped by $O(n \log  n)$ comparison sorting and expanded within the output budget.
--
--   Give one uniform deterministic program with a proof of exact output correctness and the $O(n^{2})$ worst-case total-time bound for every real input, or prove that no such program exists in the specified model. Equivalently, a negative answer shows that every correct program has unbounded worst-case running-time/$n^{2}$ ratio. Neither a bound only on the number of comparisons nor an algorithm restricted to bounded integers resolves this claim.
-- source:
--   TCS-0388, Sorting \(X + Y\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0388. Erik D. Demaine; Joseph S. B. Mitchell; Joseph O’Rourke (editors) The Open Problems Project, Problem 41 https://topp.openproblem.net/p41. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Arithmetic.lean (AtlasA.Arith.TCS0388).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS0388 :
    AtlasA.Arith.TCS0388 := by sorry
