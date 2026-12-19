-- Prove2me | Theorems.hex_52.hex_aa.Thm_CarbonPricingTraffic_section_7_affine_multi_price_lipschitz
-- name    : CarbonPricingTraffic.section_7_affine_multi_price_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:30:48.732142+00:00
-- url     : https://prove2.me/theorems/52aadd0a-13f5-58d4-add2-1b67cd16861a
-- title:
--   Strictly monotone affine travel times, several pollutants: unique equilibrium, Lipschitz in the price vector
-- statement:
--   The source motivates pricing several pollutants (Section 1, p. 4), treats weighted externality classes in Remark 4.1 (p. 25), and its Theorem 5.1 (p. 27) gives a continuous equilibrium curve for separable piecewise-affine travel times. This result gives the multi-pollutant counterpart for strictly monotone, possibly non-separable, affine travel times: the equilibrium is unique and depends Lipschitz-continuously on the whole price vector.
--
--   **Setting.**
--
--   - The travel times are $\tau_p(x)=\sum_q A_{p,q}x_q+b_p$, where $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every $z\neq0$.
--   - A finite set $J$ of pollutants has constant factors $g_{j,p}$.
--   - A price vector $\lambda\in\mathbb R^J$ gives the priced cost
--   $$
--   c^\lambda_p(x)=\tau_p(x)+\sum_{j\in J}\lambda_j g_{j,p}.
--   $$
--
--   **Claim.** There is a constant $m>0$ such that:
--
--   1. any two equilibria $x^1\in\mathrm{WE}(\lambda^1)$ and $x^2\in\mathrm{WE}(\lambda^2)$ satisfy
--   $$
--   m^2\,\|x^2-x^1\|_2^2\;\le\;\sum_p\Bigl(\sum_{j\in J}(\lambda^2_j-\lambda^1_j)\,g_{j,p}\Bigr)^2 ;
--   $$
--   2. there is a continuous map $\lambda\mapsto x(\lambda)$ on $\mathbb R^J$ with $\mathrm{WE}(\lambda)=\{x(\lambda)\}$ for every price vector $\lambda$.
--
--   Small changes of any pollutant's price therefore move the equilibrium, and with it every pollutant's total emission, only a little: there are no jumps. This is what makes it possible to search for price vectors meeting several emission budgets with continuous methods. The constant $m$ is the strong-monotonicity modulus of $A$ ([strict monotonicity implies strong monotonicity](p2m:theorem/1a26fa82-3639-52d2-98c2-b5f69d8814c2)).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1 (p. 4, several pollutants); Lemma 4.1 and Remark 4.1 (p. 25); Theorem 5.1 (p. 27, continuity of the equilibrium curve); Section 7 (p. 40), extension beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone affine travel times, several pollutants: the equilibrium is unique and
Lipschitz in the price vector** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, several pollutants; Lemma 4.1 and
Remark 4.1, p. 25; Theorem 5.1, p. 27, continuity of the equilibrium curve; Section 7, p. 40,
extending the algorithms beyond separable piecewise-affine travel times). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for `z ≠ 0`),
pollutants `j ∈ J` with constant factors `g_{j,p}`, and priced costs
`c^λ_p(x) = τ_p(x) + ∑_j λ_j g_{j,p}` for price vectors `λ ∈ ℝ^J`. Then there is `m > 0` with
1. `m² ‖x² − x¹‖₂² ≤ ∑_p (∑_j (λ²_j − λ¹_j) g_{j,p})²` for all `x¹ ∈ WE(λ¹)`, `x² ∈ WE(λ²)`;
2. a continuous map `λ ↦ x(λ)` on `ℝ^J` with `WE(λ) = {x(λ)}` for every price vector `λ`. -/
theorem section_7_affine_multi_price_lipschitz (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : J → N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧
      (∀ l₁ l₂ : J → ℝ, ∀ x₁ ∈ N.WE τ (Inst.constExt g0) l₁, ∀ x₂ ∈ N.WE τ (Inst.constExt g0) l₂,
        m ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ ip, (∑ j, (l₂ j - l₁ j) * g0 j ip) ^ 2) ∧
      ∃ xf : (J → ℝ) → N.Flow, Continuous xf ∧
        ∀ (l : J → ℝ) (y : N.Flow), y ∈ N.WE τ (Inst.constExt g0) l ↔ y = xf l := by sorry

end CarbonPricingTraffic
