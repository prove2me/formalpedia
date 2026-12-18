-- Prove2me | Theorems.hex_61.hex_62.Thm_CarbonPricingTraffic_theorem_3_1_potential_pareto_multi
-- name    : CarbonPricingTraffic.theorem_3_1_potential_pareto_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:00:09.629359+00:00
-- url     : https://prove2.me/theorems/61629440-f62d-5bc7-ad5b-b97a59e19cb7
-- title:
--   Several externality classes: implementable flows are the weakly Pareto-optimal trade-offs
-- statement:
--   Consider a traffic network with a finite set $J$ of externality classes. Let the travel times $\tau$ have a convex potential $\Phi$ and each externality function $g_j$ a convex potential $\Psi_j$ on the set $F$ of feasible flows. Call $u\in F$ *weakly Pareto-optimal* for the objectives $(\Phi,\Psi_1,\dots,\Psi_{|J|})$ if no feasible $y$ satisfies
--   $$
--   \Phi(y)<\Phi(u)\quad\text{and}\quad\Psi_j(y)<\Psi_j(u)\ \text{ for all } j\in J .
--   $$
--   Then for every $u\in F$ the following are equivalent:
--
--   1. $u$ is weakly Pareto-optimal;
--   2. either $u\in\mathrm{WE}(\lambda)$ for some price vector $\lambda\in\mathbb R^J_{\ge0}$, or there is a weight vector $\beta\in\mathbb R^J_{\ge0}$, $\beta\ne0$, such that $u$ minimizes $\sum_j\beta_j\Psi_j$ over $F$.
--
--   This extends the single-class characterization [theorem_3_1_potential_pareto](p2m:theorem/b6d53522-d069-5015-9dc2-96f1bc3325f7). Under convex potentials, the flows implementable by externality prices are, up to degenerate weightings that ignore travel time, exactly the efficient compromises between travel time and the externalities. This is a potential-game counterpart of the flow-implementability Theorem 3.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.1 (p. 10, implementability of flows) and Proposition 4.1 (p. 18); potential-game analogue for several externality classes

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Implementable flows are the weakly Pareto-optimal trade-offs, several externality classes**
(potential-game analogue of the flow-implementability characterization, Theorem 3.1, p. 10, of
Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
using Proposition 4.1, p. 18). Let `τ` have a convex potential `Φ` and every externality function
`g_j` a convex potential `Ψ_j`. A feasible flow `u` admits no feasible `y` with `Φ(y) < Φ(u)` and
`Ψ_j(y) < Ψ_j(u)` for all `j` if and only if either `u ∈ WE(λ)` for some price vector `λ ≥ 0`, or `u`
minimizes `∑_j β_j Ψ_j` over `F` for some nonzero weight vector `β ≥ 0`. -/
theorem theorem_3_1_potential_pareto_multi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Flow → N.Flow) (Ψ : J → N.Flow → ℝ)
    (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (u : N.Flow) (hu : u ∈ N.feasible) :
    (¬ ∃ y ∈ N.feasible, Φ y < Φ u ∧ ∀ j, Ψ j y < Ψ j u) ↔
      ((∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ u ∈ N.WE τ g price) ∨
        ∃ β : J → ℝ, (∀ j, 0 ≤ β j) ∧ (∃ j, 0 < β j) ∧
          ∀ y ∈ N.feasible, ∑ j, β j * Ψ j u ≤ ∑ j, β j * Ψ j y) := by sorry

end CarbonPricingTraffic
