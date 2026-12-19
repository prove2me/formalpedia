-- Prove2me | Theorems.hex_a3.hex_27.Thm_CarbonPricingTraffic_section_7_affine_emission_price_sensitivity
-- name    : CarbonPricingTraffic.section_7_affine_emission_price_sensitivity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:12:38.594916+00:00
-- url     : https://prove2.me/theorems/a327750b-6399-5b08-b755-6986178a42cc
-- title:
--   Strictly monotone affine travel times: emissions fall with the price at a bounded rate
-- statement:
--   Lemma 4.1 of the source (p. 25) shows that total emissions never increase with the carbon price. For strictly monotone affine travel times this result adds a quantitative counterpart: emissions fall with the price, but by at most a bounded amount per unit of price. It belongs to the extension beyond separable piecewise-affine travel times called for in Section 7.
--
--   **Setting.** The travel times are
--
--   $$
--   \tau_p(x) = \sum_q A_{p,q}\, x_q + b_p ,
--   $$
--
--   where $A$ is strictly monotone, $\langle z, Az\rangle > 0$ for all $z \ne 0$, but not necessarily symmetric or separable. There is one pollutant with constant path factors $g_p$. The total emission of a flow $x$ is
--
--   $$
--   G(x) = \sum_p g_p\, x_p .
--   $$
--
--   **Claim.** There is a constant $m > 0$ such that for all prices $\lambda_1 \le \lambda_2$ and equilibria $x^1 \in \mathrm{WE}(\lambda_1)$, $x^2 \in \mathrm{WE}(\lambda_2)$:
--
--   1. $G(x^2) \le G(x^1)$;
--   2. the reduction in emissions is proportional to the price increase at most,
--   $$
--   m\,\bigl(G(x^1) - G(x^2)\bigr) \;\le\; (\lambda_2 - \lambda_1)\, \|g\|_2^2 .
--   $$
--
--   Here $m$ is the strong-monotonicity modulus of $A$. The marginal emission abatement per unit of carbon price is therefore bounded by $\|g\|_2^2/m$, and the price–emission curve $\lambda \mapsto G(x(\lambda))$ is nonincreasing and Lipschitz. For a regulator, this bound limits how much any given price increase can achieve: reaching a lower emission budget needs a price increase of at least $m/\|g\|_2^2$ per unit of abatement.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 (p. 25, total externality nonincreasing in the price); Theorem 5.1 (p. 27); Section 7 (p. 40), extension beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone affine travel times: emissions fall with the price, at a bounded rate**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Lemma 4.1, p. 25: the total externality is nonincreasing in the price;
Theorem 5.1, p. 27; Section 7, p. 40, extending the algorithms beyond separable piecewise-affine
travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A`
(`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be symmetric) and constant externality
factors `g`, and write `G(x) = ∑_p g_p x_p` for the total emission. Then there is a constant
`m > 0` such that for all prices `λ₁ ≤ λ₂` and equilibria `x¹ ∈ WE(λ₁)`, `x² ∈ WE(λ₂)`:
1. `G(x²) ≤ G(x¹)` (emissions do not increase);
2. `m (G(x¹) − G(x²)) ≤ (λ₂ − λ₁) ‖g‖₂²`: the emission reduction per unit of price is at most
   `‖g‖₂² / m`. -/
theorem section_7_affine_emission_price_sensitivity (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧ ∀ l₁ l₂ : ℝ, l₁ ≤ l₂ → ∀ x₁ ∈ N.WE1 τ g0 l₁, ∀ x₂ ∈ N.WE1 τ g0 l₂,
      N.G1 g0 x₂ ≤ N.G1 g0 x₁ ∧
      m * (N.G1 g0 x₁ - N.G1 g0 x₂) ≤ (l₂ - l₁) * ∑ ip, g0 ip ^ 2 := by sorry

end CarbonPricingTraffic
