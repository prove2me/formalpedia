-- Prove2me | Theorems.hex_9b.hex_65.Thm_Cycbp_path_up
-- name    : Cycbp.path_up
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:32:32.919004+00:00
-- url     : https://prove2.me/theorems/9b65d468-1c0d-5d1a-9648-d838b407caef
-- title:
--   Round-two witness on a path: an upward $k$-path in $P_n^1$
-- statement:
--   Let $k \ge 5$ and $n$ be natural numbers. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices; and a *$k$-path* from $x$ to $y$ means a simple path on exactly $k$ vertices (that is, with $k-1$ edges) from $x$ to $y$.
--
--   Let $x, y \in \{0, \dots, n-1\}$ and let $s, p, q$ be natural numbers with
--
--   1. $s \ge 1$,
--   2. $p + q + s = k - 1$,
--   3. $y + q = x + s(k-1) + p$, i.e. $y = x + s(k-1) + p - q$,
--   4. $x + p + (k-1) < n$ (room on the right).
--
--   Then $P_n^1$ contains a $k$-path from $x$ to $y$.
--
--   Such a path is what makes the pair $xy$ an edge of the second-round graph $P_n^2$. This handles the cases of the second round of the process on $P_n$ in which the difference $y - x$ is written with $s \ge 1$. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem path_up {k n : ℕ} (hk5 : 5 ≤ k) {x y : Fin n} {s p q : ℕ} (hs : 1 ≤ s)
    (hpq : p + q + s = k - 1) (he : y.val + q = x.val + s * (k - 1) + p)
    (hroom : x.val + p + (k - 1) < n) : HasKPath (PP k n 1) k x y := by sorry

end Cycbp
