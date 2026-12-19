-- Prove2me | Theorems.hex_c8.hex_8d.Thm_CarbonPricingTraffic_section_7_affine_emission_change_identity_multi
-- name    : CarbonPricingTraffic.section_7_affine_emission_change_identity_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:25:51.34823+00:00
-- url     : https://prove2.me/theorems/c88d738f-c046-57ae-9a24-6d1cda0ebf48
-- title:
--   Affine travel times, several pollutants: $\sum_j \Delta\lambda_j\,\Delta G_j = -\langle\Delta, A\Delta\rangle$ on a common support
-- statement:
--   Lemma 4.1 and Remark 4.1 of the source (p. 25) show that emissions respond monotonically to the carbon price. With several pollutants (Section 1, p. 4) this monotonicity takes the form "price changes and emission changes are negatively correlated". For general, possibly non-separable, affine travel times this result makes that statement *exact* on any piece where the tight support is fixed (Lemma 5.3, p. 29; Lemma 5.4 and (14), p. 30).
--
--   **Setting.**
--
--   - The travel times are $\tau_p(x)=\sum_q A_{p,q}x_q+b_p$ for an arbitrary real matrix $A$.
--   - A finite set $J$ of pollutants has constant factors $g_{j,p}$ and totals $G_j(x)=\sum_p g_{j,p}x_p$.
--   - A price vector $\lambda\in\mathbb R^J$ gives the priced cost $c^\lambda_p(x)=\tau_p(x)+\sum_j\lambda_jg_{j,p}$.
--   - $x^1\in\mathrm{WE}(\lambda^1)$ and $x^2\in\mathrm{WE}(\lambda^2)$ have the same tight support: a path is cheapest for its commodity at $(\lambda^1,x^1)$ if and only if it is cheapest at $(\lambda^2,x^2)$.
--
--   **Claim.** With $\Delta=x^2-x^1$,
--
--   $$
--   \sum_{j\in J}(\lambda^2_j-\lambda^1_j)\,\bigl(G_j(x^2)-G_j(x^1)\bigr)\;=\;-\,\langle\Delta,A\Delta\rangle .
--   $$
--
--   Consequently, for monotone $A$ the price changes and emission changes are negatively correlated. For strictly monotone $A$ the correlation is strictly negative unless the equilibrium does not move. This sharpens the multi-class monotonicity inequality to an identity, and with one pollutant it reduces to the [scalar emission-change identity](p2m:theorem/28839f14-4789-58d4-838a-1db640eb9912).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1 (p. 4, several pollutants); Lemma 4.1 and Remark 4.1 (p. 25); active supports (12)-(13) and Lemma 5.3 (p. 29); Lemma 5.4 and (14) (p. 30); Section 7 (p. 40)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine travel times, several pollutants: exact identity for the emission changes between
two equilibria with a common tight support** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, several pollutants; Lemma 4.1
and Remark 4.1, p. 25; active supports (12)–(13) and Lemma 5.3, p. 29; Lemma 5.4 and (14), p. 30;
Section 7, p. 40). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with an arbitrary matrix `A`, pollutants
`j ∈ J` with constant factors `g_{j,p}` and totals `G_j(x) = ∑_p g_{j,p} x_p`, priced costs
`c^λ_p(x) = τ_p(x) + ∑_j λ_j g_{j,p}`, and let `x¹ ∈ WE(λ¹)`, `x² ∈ WE(λ²)` have the same tight
support. Then, with `Δ = x² − x¹`,
`∑_j (λ²_j − λ¹_j) (G_j(x²) − G_j(x¹)) = −⟨Δ, A Δ⟩`.
In particular, for monotone `A` the price change and the emission change are negatively
correlated, and for strictly monotone `A` strictly so unless `x¹ = x²`. -/
theorem section_7_affine_emission_change_identity_multi (N : Inst) {J : Type} [Fintype J]
    (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : J → N.Path → ℝ) (x₁ x₂ : N.Flow)
    (l₁ l₂ : J → ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : (J → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
    x₁ ∈ N.WE τ (Inst.constExt g0) l₁ → x₂ ∈ N.WE τ (Inst.constExt g0) l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    ∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
        Inst.totalExt (Inst.constExt g0) j x₁) =
      -∑ p, (x₂ p - x₁ p) * ∑ q, A p q * (x₂ q - x₁ q) := by sorry

end CarbonPricingTraffic
