-- Prove2me | Theorems.hex_bf.hex_9a.Thm_CarbonPricingTraffic_section_7_diminishing_returns
-- name    : CarbonPricingTraffic.section_7_diminishing_returns
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:16:28.271468+00:00
-- url     : https://prove2.me/theorems/bf9aafad-8157-5c1e-aa17-214087bafa88
-- title:
--   Diminishing returns: the externality gap at price $\lambda$ is $O(1/\lambda)$
-- statement:
--   Consider a traffic network with a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ have a convex potential $\Psi$ on the set $F$ of feasible flows (for constant externality factors one can take $\Psi=G$, the total externality). Let $\lambda>0$, let $x\in\mathrm{WE}(\lambda)$ be an equilibrium at price $\lambda$, and let $x_0\in\mathrm{WE}(0)$ be an unpriced equilibrium. Then for every feasible flow $y$:
--
--   1. $$\Psi(x)-\Psi(y)\le\frac{\Phi(y)-\Phi(x)}{\lambda};$$
--   2. $$\Psi(x)-\Psi(y)\le\frac{\Phi(y)-\Phi(x_0)}{\lambda},$$ so the remaining gap to any target level $\Psi(y)$ decays at rate $1/\lambda$, with constant equal to the travel-time-potential cost $\Phi(y)-\min_F\Phi$ of the target;
--   3. $$\Phi(x)-\Phi(x_0)\le\lambda\bigl(\Psi(x_0)-\Psi(x)\bigr),$$ i.e. the travel-time potential increases by at most $\lambda$ times the achieved reduction of the externality potential.
--
--   Section 7 of the source observes in its computational study that a substantial share of the attainable emission reduction occurs already at comparatively low prices, with progressively smaller reductions at higher prices. Item 2 is a theoretical counterpart: the emission gap to the best attainable level is $O(1/\lambda)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (p. 39, diminishing emission reductions at higher prices), proved via the exchange argument of Lemma 4.1 (p. 25) and Proposition 4.1 (p. 18)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Diminishing returns of externality pricing** (a theoretical counterpart of the observation in
Section 7 of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 39, that most of the attainable emission reduction occurs at low prices; proved
with the exchange argument of Lemma 4.1, p. 25). Assume `|J| = 1`, `τ` has a convex potential `Φ` and
the externality function `g` has a convex potential `Ψ` (for constant externalities `Ψ = G`). Let
`λ > 0` and `x ∈ WE(λ)`, and let `x₀ ∈ WE(0)` be an unpriced equilibrium. Then for every feasible `y`:
1. `Ψ(x) - Ψ(y) ≤ (Φ(y) - Φ(x)) / λ`;
2. `Ψ(x) - Ψ(y) ≤ (Φ(y) - Φ(x₀)) / λ`, so the remaining gap to any target level `Ψ(y)` decays like
   `1/λ`, with constant the travel-time-potential cost `Φ(y) - min Φ` of the target;
3. `Φ(x) - Φ(x₀) ≤ λ (Ψ(x₀) - Ψ(x))`: the travel-time potential grows by at most `λ` times the
   achieved reduction of `Ψ`. -/
theorem section_7_diminishing_returns (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 < t) (x : N.Flow)
    (hx : x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t)) (x₀ : N.Flow)
    (hx₀ : x₀ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => 0)) :
    (∀ y ∈ N.feasible, Ψ x - Ψ y ≤ (Φ y - Φ x) / t) ∧
      (∀ y ∈ N.feasible, Ψ x - Ψ y ≤ (Φ y - Φ x₀) / t) ∧
      Φ x - Φ x₀ ≤ t * (Ψ x₀ - Ψ x) := by sorry

end CarbonPricingTraffic
