-- Prove2me | Theorems.hex_8c.hex_fe.Thm_CarbonPricingTraffic_section_7_affine_curve_lipschitz
-- name    : CarbonPricingTraffic.section_7_affine_curve_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:09:33.213535+00:00
-- url     : https://prove2.me/theorems/8cfe61b8-eb1a-5780-851c-96888b4a57f1
-- title:
--   Strictly monotone affine travel times: the equilibrium curve is Lipschitz continuous in the price
-- statement:
--   Theorem 5.1 of the source (p. 27) gives a *continuous*, piecewise-affine equilibrium curve $\lambda \mapsto x(\lambda)$ for separable piecewise-affine travel times. This result supplies the continuity half, with a quantitative Lipschitz bound, for general strictly monotone affine travel times, a setting Section 7 lists as open for the paper's algorithms.
--
--   **Setting.** The travel times are
--
--   $$
--   \tau_p(x) = \sum_q A_{p,q}\, x_q + b_p ,
--   $$
--
--   where the matrix $A$ is strictly monotone, $\langle z, Az\rangle > 0$ for all $z \neq 0$, but need not be symmetric or separable. There is one pollutant with constant path factors $g_p$, and the priced cost at carbon price $\lambda$ is $\tau_p(x) + \lambda g_p$.
--
--   **Claim.**
--
--   1. There is a constant $m > 0$ such that any two equilibria $x^1 \in \mathrm{WE}(\lambda_1)$ and $x^2 \in \mathrm{WE}(\lambda_2)$ satisfy
--   $$
--   m^2\, \|x^2 - x^1\|_2^2 \;\le\; (\lambda_2 - \lambda_1)^2\, \|g\|_2^2 .
--   $$
--   2. Consequently there is a continuous map $\lambda \mapsto x(\lambda)$ with $\mathrm{WE}(\lambda) = \{x(\lambda)\}$ for every $\lambda$.
--
--   Together with the [piecewise-affine structure for strictly monotone affine costs](p2m:theorem/a59f8238-d7e3-57ea-a045-0048774cec1c), this gives the counterpart of Theorem 5.1 for this class. The equilibrium curve is unique, continuous, and Lipschitz with constant $\|g\|_2/m$, and it is piecewise affine with at most $2^{|\mathcal P|}$ pieces. The constant $m$ is the strong-monotonicity modulus of $A$, which exists because a strictly monotone quadratic form on a finite-dimensional space is bounded below on the unit sphere.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1 (p. 27, continuous equilibrium curve, separable piecewise-affine case); Lemma 4.1 (p. 25); Section 7 (p. 40), extension beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone affine travel times: the equilibrium curve is Lipschitz continuous in the
price** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Theorem 5.1, p. 27: "a continuous, piecewise affine function `λ ↦ x(λ)`", there
for separable piecewise-affine travel times; Lemma 4.1, p. 25; Section 7, p. 40, extending the
algorithms beyond separable piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p`
with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be
symmetric) and constant externality factors `g`. Then
1. there is a constant `m > 0` such that any two equilibria `x¹ ∈ WE(λ₁)`, `x² ∈ WE(λ₂)` satisfy
   `m² ‖x² − x¹‖₂² ≤ (λ₂ − λ₁)² ‖g‖₂²`;
2. consequently the unique equilibrium `x(λ)` at each price `λ` depends continuously on `λ`:
   there is a continuous map `λ ↦ x(λ)` with `WE(λ) = {x(λ)}` for every `λ`. -/
theorem section_7_affine_curve_lipschitz (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧
      (∀ (l₁ l₂ : ℝ), ∀ x₁ ∈ N.WE1 τ g0 l₁, ∀ x₂ ∈ N.WE1 τ g0 l₂,
        m ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ (l₂ - l₁) ^ 2 * ∑ ip, g0 ip ^ 2) ∧
      ∃ xf : ℝ → N.Flow, Continuous xf ∧ ∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l := by sorry

end CarbonPricingTraffic
