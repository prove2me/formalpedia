-- Prove2me | Theorems.hex_c5.hex_d3.Thm_Cycbp_path_S0_II
-- name    : Cycbp.path_S0_II
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:33:01.871421+00:00
-- url     : https://prove2.me/theorems/c5d3820e-b54b-5bfc-99d2-154a479718c1
-- title:
--   Round-two witness on a path, case $s = 0$ near the left end
-- statement:
--   Let $k \ge 5$ and $n$ be natural numbers. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices; and a *$k$-path* from $x$ to $y$ means a simple path on exactly $k$ vertices (that is, with $k-1$ edges) from $x$ to $y$.
--
--   Let $x, y \in \{0, \dots, n-1\}$ and $p, q$ natural numbers with
--
--   1. $q \ge 1$,
--   2. $p + q = k - 1$,
--   3. $y + q = x + p$, i.e. $y = x + (p - q)$,
--   4. $q + 1 < p$,
--   5. $x + 1 < q$ (the vertex $x$ is close to the left end $0$),
--   6. $(k-1) + p \le n$.
--
--   Then $P_n^1$ contains a $k$-path from $x$ to $y$.
--
--   This complements the previous case with room on the left, so that every pair with a difference of this form becomes an edge in the second round of the process on $P_n$. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem path_S0_II {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : x.val + 1 < q) (hr : (k - 1) + p ≤ n) : HasKPath (PP k n 1) k x y := by sorry

end Cycbp
