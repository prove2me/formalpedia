-- Prove2me | Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj
-- name    : Cycbp.PP1_adj
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:31:12.590562+00:00
-- url     : https://prove2.me/theorems/7a5ef4db-127f-5879-bc64-79d17a51809d
-- title:
--   Edges after one round on a path: differences $1$ and $k-1$
-- statement:
--   Let $k \ge 3$ and $n$ be natural numbers. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices.
--
--   For all vertices $x, y \in \{0, \dots, n-1\}$, $xy$ is an edge of $P_n^1$ if and only if
--
--   $$
--   x + 1 = y \;\text{ or }\; y + 1 = x \;\text{ or }\; x + (k-1) = y \;\text{ or }\; y + (k-1) = x,
--   $$
--
--   i.e. $|x - y| \in \{1, k-1\}$.
--
--   This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem PP1_adj {k n : ℕ} (hk : 3 ≤ k) {x y : Fin n} :
    (PP k n 1).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ x.val + (k - 1) = y.val ∨ y.val + (k - 1) = x.val) := by sorry

end Cycbp
