-- Prove2me | Theorems.hex_ca.hex_cf.Thm_CarbonPricingTraffic_section_7_affine_support_convex_multi
-- name    : CarbonPricingTraffic.section_7_affine_support_convex_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:23:41.561552+00:00
-- url     : https://prove2.me/theorems/cacfbad5-87fa-51ec-8ee0-a1107c665366
-- title:
--   Affine travel times, several pollutants: price vectors with a common support form a convex region
-- statement:
--   The source motivates pricing several pollutants at once (Section 1, p. 4) and treats weighted externality classes in Remark 4.1 (p. 25). Its algorithms rest on the fact that, for a fixed support, the equilibrium conditions are linear (Lemma 5.3, p. 29; Lemma 5.4 and (14), p. 30). This result carries that convexity from a scalar price to **price vectors**, for general, possibly non-separable, affine travel times, as part of the extension asked for in Section 7.
--
--   **Setting.**
--
--   - The travel times are $\tau_p(x)=\sum_q A_{p,q}x_q+b_p$ for an arbitrary real matrix $A$.
--   - There is a finite set $J$ of pollutants with constant factors $g_{j,p}$.
--   - A price vector $\lambda\in\mathbb R^J$ gives the priced cost
--   $$
--   c^\lambda_p(x)=\tau_p(x)+\sum_{j\in J}\lambda_j\,g_{j,p}.
--   $$
--   - $x^1\in\mathrm{WE}(\lambda^1)$ and $x^2\in\mathrm{WE}(\lambda^2)$ have the same tight support: a path is cheapest for its commodity at $(\lambda^1,x^1)$ if and only if it is cheapest at $(\lambda^2,x^2)$.
--
--   **Claim.** For every $\mu\in[0,1]$, set $\lambda^\mu=\mu\lambda^1+(1-\mu)\lambda^2$ and $x^\mu=\mu x^1+(1-\mu)x^2$. Then:
--
--   1. $x^\mu$ is a Wardrop equilibrium at the price vector $\lambda^\mu$;
--   2. the tight support of $x^\mu$ at $\lambda^\mu$ is the same common support.
--
--   Hence the price vectors inducing a given support, through equilibria compatible with that support, form a convex region of $\mathbb R^J$ on which equilibria can be interpolated affinely. This is the multi-pollutant counterpart of the support intervals $\Lambda(\mathcal S)$. It means that the region of price vectors meeting a vector of emission budgets can be explored region by region with linear algebra.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1 (p. 4, several pollutants); Remark 4.1 (p. 25); active supports (12)-(13) and Lemma 5.3 (p. 29); Lemma 5.4 and (14) (p. 30); Section 7 (p. 40), extension beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine travel times, several pollutants: price vectors with a common tight support form a
convex set on which equilibria interpolate** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, pricing several pollutants;
Remark 4.1, p. 25, weighted externality classes; active supports (12)–(13) and Lemma 5.3, p. 29;
Lemma 5.4 and (14), p. 30; Section 7, p. 40, extending the algorithms beyond separable
piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with an arbitrary matrix
`A`, a finite set `J` of pollutants with constant factors `g_{j,p}`, and priced costs
`c^λ_p(x) = τ_p(x) + ∑_j λ_j g_{j,p}` for price vectors `λ ∈ ℝ^J`. Let `x¹ ∈ WE(λ¹)` and
`x² ∈ WE(λ²)` have the same tight support (a path is cheapest for its commodity at `(λ¹, x¹)` iff
it is at `(λ², x²)`). Then for every `μ ∈ [0, 1]`, with `λ^μ = μ λ¹ + (1 − μ) λ²` and
`x^μ = μ x¹ + (1 − μ) x²`,
1. `x^μ ∈ WE(λ^μ)`;
2. the tight support of `x^μ` at `λ^μ` is the same common support. -/
theorem section_7_affine_support_convex_multi (N : Inst) {J : Type} [Fintype J]
    (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : J → N.Path → ℝ) (x₁ x₂ : N.Flow)
    (l₁ l₂ : J → ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : (J → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
    x₁ ∈ N.WE τ (Inst.constExt g0) l₁ → x₂ ∈ N.WE τ (Inst.constExt g0) l₂ →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c l₂ x₂ ip ≤ c l₂ x₂ ⟨ip.1, q⟩)) →
    ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      μ • x₁ + (1 - μ) • x₂ ∈ N.WE τ (Inst.constExt g0) (μ • l₁ + (1 - μ) • l₂) ∧
      ∀ ip : N.Path,
        (∀ q : N.P ip.1, c (μ • l₁ + (1 - μ) • l₂) (μ • x₁ + (1 - μ) • x₂) ip ≤
            c (μ • l₁ + (1 - μ) • l₂) (μ • x₁ + (1 - μ) • x₂) ⟨ip.1, q⟩) ↔
          (∀ q : N.P ip.1, c l₁ x₁ ip ≤ c l₁ x₁ ⟨ip.1, q⟩) := by sorry

end CarbonPricingTraffic
