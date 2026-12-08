-- Prove2me | Theorems.hex_cb.hex_ae.Thm_TCS500_Atlas_TCS0408
-- name    : TCS500.Atlas.TCS0408
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:59.185258+00:00
-- url     : https://prove2.me/theorems/cbae15da-c6a3-5102-877e-e782fca0e49c
-- title:
--   Near-linear-time exact planar Euclidean matching (TCS-0408)
-- statement:
--   Is there one uniform deterministic algorithm and universal constants $C>0$, $a\in\mathbb N_{\ge1}$ that compute a minimum-length perfect matching of any $2n$ distinct points in $\mathbb R^2$, for every $n\ge1$, in at most
--
--   $$
--   Cn\bigl(\log_2(n+2)\bigr)^a
--   $$
--
--    worst-case steps in the exact real-arithmetic model below? The output is a list of $n$ unordered index pairs, each index occurring once, minimizing $\sum_{\{i,j\}\in M}\sqrt{(x_i-x_j)^2+(y_i-y_j)^2}$. The input consists only of the coordinates, with no bipartition or geometric promise.
--
--   The coordinates are arbitrary real numbers supplied in an indexed array. No general-position, bounded-spread, coordinate-precision or unique-optimum promise is made; any minimizing matching is acceptable. An algorithm is one finite deterministic program, valid for every input size, with rational program constants, no advice and no oracle. It has exact real registers and an indexed memory. A real arithmetic operation $+,-,\times,/$ on its domain, a nonnegative square root, a comparison, a register copy, or an indexed read or write costs one step. Integer addresses and loop counters use ordinary arithmetic and comparisons on $O(\log(n+t+2))$-bit words after $t$ steps, with a program-dependent constant in this word bound; there is no floor, bit extraction from reals, or operation that solves an entire optimization problem. Input access, memory operations and output are charged. Running time is the supremum of the number of steps over all valid inputs of the given size. All programs must halt and be correct on every valid input. This fixes the conventional geometric arithmetic interpretation of the source; it is not a bit-complexity question about sums of square roots. The main problem is unrestricted perfect matching: no red/blue partition is supplied.
--
--   Prove in Lean that one deterministic algorithm computes a minimum-length perfect matching within the stated worst-case time for all planar point sets, or that every proposed algorithm and bound fail on an admissible input.
-- source:
--   TCS-0408, Near-linear-time exact planar Euclidean matching, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0408. Erik D. Demaine; Joseph S. B. Mitchell; Joseph O’Rourke (editors) The Open Problems Project: Minimum Euclidean Matching in 2D, Problem 6; main exact matching question and related bipartite variant. https://topp.openproblem.net/p6. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/RealPrograms.lean (Atlas500.B.tcs0408).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS0408 :
    Atlas500.B.tcs0408 := by sorry
