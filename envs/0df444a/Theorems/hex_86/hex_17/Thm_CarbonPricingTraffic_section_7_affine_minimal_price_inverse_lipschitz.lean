-- Prove2me | Theorems.hex_86.hex_17.Thm_CarbonPricingTraffic_section_7_affine_minimal_price_inverse_lipschitz
-- name    : CarbonPricingTraffic.section_7_affine_minimal_price_inverse_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:19:24.261017+00:00
-- url     : https://prove2.me/theorems/86170775-4a21-5b76-bbf5-2c658fe0ad4d
-- title:
--   Non-separable affine travel times: tightening the budget by $\Delta B$ raises the minimal price by at least $m\,\Delta B/\|g\|^2$
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the minimal carbon price that implements an emission budget reacts at least linearly to a tightening of the budget. Each further unit of emission reduction costs a definite amount of additional price.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. It need not be symmetric. Let $g$ be constant externality factors, $G(x)=\sum_p g_p x_p$, and let $x^0$ be the equilibrium without pricing. For a budget $B$ let
--   $$\lambda^*(B)=\min\{\lambda\ge0:\ G(x)\le B\ \text{for some } x\in\mathrm{WE}(\lambda)\}$$
--   be the minimal implementing price, when it exists.
--
--   Then there is a constant $m>0$ such that for all budgets $B_1\le B_2\le G(x^0)$ whose minimal implementing prices exist,
--   $$m\,(B_2-B_1)\le\bigl(\lambda^*(B_1)-\lambda^*(B_2)\bigr)\,\|g\|_2^2 .$$
--
--   So $B\mapsto\lambda^*(B)$ is nonincreasing, and on the relevant range $B\le G(x^0)$ its decrease is at least proportional to the increase of $B$. When $g\ne0$, a budget cut of $\Delta B$ requires a price increase of at least $m\,\Delta B/\|g\|_2^2$. The case $B_2=G(x^0)$, where $\lambda^*(B_2)=0$, recovers a lower bound on the price needed to reduce emissions below the unpriced level.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Theorem 5.2 (p. 32, minimal price with G(x(λ)) ≤ B); proof of Lemma 5.6 (p. 34); Lemma 4.1 (p. 25); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: tightening the budget raises the
minimal implementing price at least linearly** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2: the minimal price `λ` with `G(x(λ)) ≤ B`, Theorem
5.2, p. 32, and its well-definedness in the proof of Lemma 5.6, p. 34; Lemma 4.1, p. 25; Section 7,
p. 40, extending the algorithms beyond separable piecewise-affine travel times). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every
nonzero `z`; `A` need not be symmetric), constant externality factors `g`, and
`G(x) = ∑_p g_p x_p`. Then there is a constant `m > 0` such that for all budgets
`B₁ ≤ B₂ ≤ G(x⁰)` (`x⁰` the equilibrium without pricing) whose minimal implementing prices
`λ*(B₁)`, `λ*(B₂)` exist,
`m (B₂ − B₁) ≤ (λ*(B₁) − λ*(B₂)) ‖g‖₂²`. -/
theorem section_7_affine_minimal_price_inverse_lipschitz (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧ ∀ B₁ B₂ l₁ l₂ : ℝ, B₁ ≤ B₂ → (∀ x₀ ∈ N.WE1 τ g0 0, B₂ ≤ N.G1 g0 x₀) →
      IsLeast {l | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B₁} l₁ →
      IsLeast {l | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B₂} l₂ →
      m * (B₂ - B₁) ≤ (l₁ - l₂) * ∑ ip, g0 ip ^ 2 := by sorry

end CarbonPricingTraffic
