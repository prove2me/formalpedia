-- Prove2me | Theorems.hex_b6.hex_d5.Thm_CarbonPricingTraffic_theorem_3_1_potential_pareto
-- name    : CarbonPricingTraffic.theorem_3_1_potential_pareto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:44:37.714484+00:00
-- url     : https://prove2.me/theorems/b6d53522-d069-5015-9dc2-96f1bc3325f7
-- title:
--   Implementable flows are the weakly Pareto-optimal trade-offs between $\Phi$ and $\Psi$
-- statement:
--   Consider a traffic network with a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ have a convex potential $\Psi$ on the set $F$ of feasible flows (for constant externalities, $\Psi=G$ is the total externality). Call a feasible flow $u$ *weakly Pareto-optimal* for the two objectives $(\Phi,\Psi)$ if there is no feasible flow $y$ with
--   $$
--   \Phi(y)<\Phi(u)\quad\text{and}\quad\Psi(y)<\Psi(u).
--   $$
--   Then for every $u\in F$ the following are equivalent:
--
--   1. $u$ is weakly Pareto-optimal for $(\Phi,\Psi)$;
--   2. $u$ is implementable, i.e. $u\in\mathrm{WE}(\lambda)$ for some price $\lambda\ge0$, or $u$ minimizes $\Psi$ over $F$.
--
--   Theorem 3.1 of the source characterizes implementable flows for general travel times by a linear program built at the candidate flow. When travel times and externalities have convex potentials, the implementable flows are, up to the minimizers of $\Psi$ (the limit $\lambda\to\infty$), exactly the efficient trade-offs between the travel-time potential and the externality potential. Pricing externalities can therefore realize every efficient compromise between the two, and nothing else.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.1 (p. 10, implementability of flows) and Proposition 4.1 (p. 18, equilibria as potential minimizers); potential-game analogue

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Implementable flows are the weakly Pareto-optimal trade-offs** (potential-game analogue of the
flow-implementability characterization, Theorem 3.1, p. 10, of Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, using Proposition 4.1, p. 18). Assume
`|J| = 1`, `τ` has a convex potential `Φ` and the externality function `g` has a convex potential `Ψ`.
A feasible flow `u` is weakly Pareto-optimal for the two objectives `(Φ, Ψ)` on `F` — no feasible `y`
has both `Φ(y) < Φ(u)` and `Ψ(y) < Ψ(u)` — if and only if `u` is implementable (`u ∈ WE(λ)` for some
`λ ≥ 0`) or `u` minimizes `Ψ` over `F`. -/
theorem theorem_3_1_potential_pareto (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (u : N.Flow) (hu : u ∈ N.feasible) :
    (¬ ∃ y ∈ N.feasible, Φ y < Φ u ∧ Ψ y < Ψ u) ↔
      ((∃ t : ℝ, 0 ≤ t ∧ u ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t)) ∨
        ∀ y ∈ N.feasible, Ψ u ≤ Ψ y) := by sorry

end CarbonPricingTraffic
