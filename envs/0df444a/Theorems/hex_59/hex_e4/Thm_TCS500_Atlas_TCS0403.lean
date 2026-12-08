-- Prove2me | Theorems.hex_59.hex_e4.Thm_TCS500_Atlas_TCS0403
-- name    : TCS500.Atlas.TCS0403
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:59.689504+00:00
-- url     : https://prove2.me/theorems/59e455b8-1703-585f-abaf-fbae624797f9
-- title:
--   Near-linear-time exact Euclidean minimum spanning trees (TCS-0403)
-- statement:
--   For every fixed integer $d\ge3$, is there one deterministic algorithm $A_d$, a constant $C_d>0$, and an integer $a_d\ge1$ that compute an exact Euclidean minimum spanning tree of any $n\ge2$ distinct points in $\mathbb R^d$ in at most
--
--   $$
--   C_d n\bigl(\log_2(n+2)\bigr)^{a_d}
--   $$
--
--    worst-case steps in the real-arithmetic model below? The input is an array of coordinates $p_1,\ldots,p_n$. The output is a list of $n-1$ index pairs forming a connected acyclic graph $T$ minimizing $\sum_{\{i,j\}\in T}\|p_i-p_j\|_2$. The program and constants may depend on fixed $d$, but not on $n$ or the coordinates.
--
--   The Euclidean distance is $\|p-q\|_2=(\sum_{j=1}^d(p_j-q_j)^2)^{1/2}$. Coordinates are arbitrary exact reals; there is no general-position, bounded-spread or unique-optimum promise. Any minimum tree is a correct output. The complete graph and its edge weights are implicit, so reading every possible edge is not a required part of the input. For each fixed $d$, the algorithm is one finite deterministic program for all $n$ and all coordinates, with rational constants, exact real registers and indexed memory. Each operation $+,-,\times,/$ on its domain, nonnegative square root, comparison, copy, indexed read or write costs one step. Addresses and counters are integers of $O_d(\log(n+t+2))$ bits after $t$ steps, with ordinary arithmetic and comparisons charged per word operation. There is no floor or bit extraction from real registers, advice depending on the input size, or geometric oracle. All input access and output steps count. Worst-case time is the supremum over all valid size-$n$ inputs. Constants and programs may depend on fixed $d$, but not on $n$ or the coordinates; no simultaneous polynomial dependence on variable dimension is requested.
--
--   For each fixed $d\ge3$, prove in Lean that a deterministic algorithm returns an exact minimum spanning tree within the stated worst-case real-arithmetic bound. A refutation must exclude every such algorithm and exponent for at least one fixed dimension.
-- source:
--   TCS-0403, Near-linear-time exact Euclidean minimum spanning trees, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0403. Erik D. Demaine; Joseph S. B. Mitchell; Joseph O’Rourke (editors) The Open Problems Project: Euclidean Minimum Spanning Tree, Problem 5, statement and graph-versus-geometric comparison; revision 7 July 2002. https://topp.openproblem.net/p5. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/RealPrograms.lean (Atlas500.B.tcs0403).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS0403 :
    Atlas500.B.tcs0403 := by sorry
