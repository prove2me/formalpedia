-- Prove2me | Theorems.hex_65.hex_66.Thm_CollectiveTreeExploration_Async_P32_repair_cost
-- name    : CollectiveTreeExploration.Async.P32.repair_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:38:50.983527+00:00
-- url     : https://prove2.me/theorems/656651f9-0be0-5744-a9fa-9646258b0ac4
-- title:
--   Repairs have nonpositive amortized cost
-- statement:
--   Throughout, $k\ge 2$, $T$ is a tree of the continuous tree-mining game with edge lengths $d_u$ and root $r$, $y=y(T)$ is the fractional minimizer of the multiscale power regularizer of $T$ (total mass $k$), masses $x_u,y_u$ of a vertex $u$ denote the total mass at or below $u$, and the potential of an integral configuration $x$ is
--
--   $$P(T,x,y)=8\sum_{u\neq r} d_u\Big(x_u-y_u-\tfrac12\Big)_+.$$
--
--   Let $x$ be an integral configuration of $k$ miners on the leaves of $T$ and assume $y_\ell\ge 1/2$ at every leaf. Let $x=x^0,x^1,\dots,x^N$ be the successive configurations of the repair rule a) of Section 3.1 (while some leaf $\ell$ has $x_\ell-y_\ell\ge 3/2$, move one miner from $\ell$ to a leaf reached by descending through underloaded vertices from the first ancestor $v$ of $\ell$ with $x_v-y_v<3/2$). Then
--
--   $$\sum_{i=1}^{N}\mathrm{OT}_d(x^{i-1},x^i)+P(T,x^N,y)\le P(T,x,y).$$
--
--   This is item a) of the potential argument proving $C_x\le 128\,C_y$ in Proposition 3.2: repairs never increase $C_x+P$.
--
--   **Formalization Note** The repair sequence is the platform's `repairMoves`, which stops at the first stable configuration.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, proof of Proposition 3.2, Appendix A (pp.15–16), item a) Repair

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy

namespace CollectiveTreeExploration.Async.P32

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

/-- Amortized cost of repairs (proof of Proposition 3.2, Appendix A, p.15, item a): with
`P(x, y) = 8 ∑_{u ≠ r} d_u (x_u - y_u - 1/2)_+`, the movement cost of the whole repair sequence
of rule a) (relative to the fractional minimizer `y` of a game tree with `y_ℓ ≥ 1/2` at every
leaf) plus the final potential is at most the initial potential. -/
theorem repair_cost (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hy : ∀ ℓ ∈ T.leaves, (1 / 2 : ℝ) ≤ T.fracMin k ℓ) :
    T.transferCost x (T.repairMoves (T.fracMin k) x) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (T.repairAll (T.fracMin k) x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) ≤
      ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) := by sorry

end CollectiveTreeExploration.Async.P32
