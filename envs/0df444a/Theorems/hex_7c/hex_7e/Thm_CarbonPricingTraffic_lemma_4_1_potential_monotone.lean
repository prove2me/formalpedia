-- Prove2me | Theorems.hex_7c.hex_7e.Thm_CarbonPricingTraffic_lemma_4_1_potential_monotone
-- name    : CarbonPricingTraffic.lemma_4_1_potential_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:47:16.412275+00:00
-- url     : https://prove2.me/theorems/7c7ea760-cac0-59fc-9adc-432b591e7ffb
-- title:
--   Monotonicity of the externality potential in the price (Lemma 4.1 for non-constant externalities)
-- statement:
--   Consider a traffic network with a single externality class ($|J|=1$). Let the travel times $\tau$ have a convex potential $\Phi$ on the set $F$ of feasible flows, and let the externality function $g$ (not necessarily constant) have a convex potential $\Psi$ on $F$, i.e. $\partial\Psi/\partial x_{i,p}=g_{i,p}$. For a price $\lambda\ge0$ the priced cost is $c^\lambda=\tau+\lambda g$, and $\mathrm{WE}(\lambda)$ denotes its Wardrop equilibria.
--
--   Let $0\le\lambda_1<\lambda_2$, $x_1\in\mathrm{WE}(\lambda_1)$ and $x_2\in\mathrm{WE}(\lambda_2)$. Then
--   $$
--   \Psi(x_1)\ \ge\ \Psi(x_2)\qquad\text{and}\qquad \Phi(x_1)\ \le\ \Phi(x_2).
--   $$
--
--   For constant externality factors one may take $\Psi=G$, the total externality, and the statement reduces to Lemma 4.1. For non-constant externalities the total externality $G$ can increase with the price (Example 4.3, a Braess-type network), but the externality *potential* $\Psi$ still decreases, and the travel-time potential still increases.
--
--   **Formalization Note** The price is the constant function `fun _ => t` on the singleton class set `Unit`, and `IsConvexPotential` requires differentiability on the nonnegative orthant, gradient equal to the cost on feasible flows, and convexity on $F$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and its proof (p. 25), generalized to non-constant externalities with a convex potential; cf. Example 4.3 (p. 26)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Monotonicity of the externality potential** (generalization of Lemma 4.1 of Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 25, to
non-constant externalities; cf. Example 4.3, p. 26, where the total externality itself is not
monotone). Assume `|J| = 1`, `τ` has a convex potential `Φ` and the externality function `g` has a
convex potential `Ψ`. Then for prices `0 ≤ λ₁ < λ₂` and Wardrop equilibria `x₁ ∈ WE(λ₁)`,
`x₂ ∈ WE(λ₂)`: `Ψ(x₁) ≥ Ψ(x₂)` and `Φ(x₁) ≤ Φ(x₂)`. -/
theorem lemma_4_1_potential_monotone (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (x₁ x₂ : N.Flow) (hx₁ : x₁ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₁))
    (hx₂ : x₂ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₂)) :
    Ψ x₂ ≤ Ψ x₁ ∧ Φ x₁ ≤ Φ x₂ := by sorry

end CarbonPricingTraffic
