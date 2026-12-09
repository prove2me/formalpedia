-- Prove2me | Theorems.hex_71.hex_27.Thm_Cycbp_PP_rev
-- name    : Cycbp.PP_rev
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:32:11.076567+00:00
-- url     : https://prove2.me/theorems/71278d65-9d6e-5069-9199-2e9ebff68bad
-- title:
--   The process on $P_n$ commutes with reversal $v \mapsto n-1-v$
-- statement:
--   Let $k, n, i$ be natural numbers. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices. Write $\bar v = n - 1 - v$ for the reflection of a vertex $v \in \{0, \dots, n-1\}$.
--
--   For all vertices $x, y$,
--
--   $$
--   \bar x \bar y \in E(P_n^i) \iff xy \in E(P_n^i).
--   $$
--
--   This reflection symmetry lets one assume, when exhibiting an edge of $P_n^i$, that the pair lies closer to one chosen end of the path. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem PP_rev (k n i : ℕ) (x y : Fin n) :
    (PP k n i).Adj (Fin.rev x) (Fin.rev y) ↔ (PP k n i).Adj x y := by sorry

end Cycbp
