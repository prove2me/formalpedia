-- Prove2me | Theorems.hex_a4.hex_15.Thm_Cycbp_path_S0_I
-- name    : Cycbp.path_S0_I
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:32:49.971105+00:00
-- url     : https://prove2.me/theorems/a415d4fa-88a9-5b7c-9cb1-646ebfa430c6
-- title:
--   Round-two witness on a path, case $s = 0$ with room on the left
-- statement:
--   Let $k \ge 5$ and $n$ be natural numbers. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices; and a *$k$-path* from $x$ to $y$ means a simple path on exactly $k$ vertices (that is, with $k-1$ edges) from $x$ to $y$.
--
--   Let $x, y \in \{0, \dots, n-1\}$ and $p, q$ natural numbers with
--
--   1. $q \ge 1$,
--   2. $p + q = k - 1$,
--   3. $y + q = x + p$, i.e. $y = x + (p - q)$,
--   4. $q + 1 < p$,
--   5. $q \le x + 1$ (room on the left),
--   6. $x + (k-1) + 1 < n$ (room on the right).
--
--   Then $P_n^1$ contains a $k$-path from $x$ to $y$.
--
--   This is one of the explicit witnesses showing that a pair whose difference has the form $p - q$ with $p + q = k-1$ becomes an edge in the second round of the process on $P_n$. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem path_S0_I {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {p q : ℕ} (hq : 1 ≤ q)
    (hpq : p + q = k - 1) (he : y.val + q = x.val + p) (hpq2 : q + 1 < p)
    (hl : q ≤ x.val + 1) (hr : x.val + (k - 1) + 1 < n) : HasKPath (PP k n 1) k x y := by sorry

end Cycbp
