-- Prove2me | Theorems.hex_9b.hex_7d.Thm_CarbonPricingTraffic_section_7_cost_effective_abatement_multi
-- name    : CarbonPricingTraffic.section_7_cost_effective_abatement_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:37:24.677989+00:00
-- url     : https://prove2.me/theorems/9b7dc158-5ff2-5b3f-acde-b8d14da85c12
-- title:
--   Multi-pollutant prices are $\alpha/(1-\beta)$-cost-effective
-- statement:
--   Let $\tau$ be $(\alpha,\beta)$-smooth on the set $F$ of feasible flows (Definition 3.1), and write $T(x)=\sum_{i,p}\tau_{i,p}(x)x_{i,p}$ for the total travel time. Let $J$ be a finite set of pollutants with constant emission factors $g_{i,p,j}$ and totals $G_j(x)=\sum_{i,p}g_{i,p,j}x_{i,p}$. Let $x\in\mathrm{WE}(\lambda)$ be a Wardrop equilibrium under a price vector $\lambda\in\mathbb R^J$. Then for every feasible flow $y$,
--   $$(1-\beta)\,T(x)\le\alpha\,T(y)+\sum_{j\in J}\lambda_j\bigl(G_j(y)-G_j(x)\bigr).$$
--   In particular, if $\lambda\ge0$, then
--   $$T(x)\le\frac{\alpha}{1-\beta}\,T(y)\qquad\text{for every feasible }y\text{ with }G_j(y)\le G_j(x)\text{ for all }j\in J.$$
--
--   Pricing several pollutants simultaneously (Section 1, "Pricing multiple pollutants") is therefore cost-effective up to the price-of-anarchy factor. Whatever vector of emission levels the prices reach, no feasible flow reaches it (or a componentwise lower one) with total travel time below $\frac{1-\beta}{\alpha}$ times that of the equilibrium.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 (Pricing multiple pollutants); Section 7, p. 39; Definition 3.1 and PoA bound, p. 14

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Cost-effectiveness of multi-pollutant pricing** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, "Pricing multiple
pollutants", and Section 7, p. 39, quantified with the smoothness argument of Definition 3.1, p. 14).
Let `τ` be `(α, β)`-smooth, let the externality classes `j ∈ J` have constant factors `g_{i,p,j}`,
and let `x ∈ WE(λ)` for a price vector `λ`. Then for every feasible `y`,
`(1 − β) ⟨τ(x), x⟩ ≤ α ⟨τ(y), y⟩ + ∑_j λ_j (G_j(y) − G_j(x))`. In particular, if `λ ≥ 0`, then
`⟨τ(x), x⟩ ≤ α/(1 − β) · ⟨τ(y), y⟩` for every feasible `y` with `G_j(y) ≤ G_j(x)` for all `j`. -/
theorem section_7_cost_effective_abatement_multi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (α β : ℝ) (hs : IsSmooth N τ α β) (g0 : J → N.Path → ℝ)
    (price : J → ℝ) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) price)
    (y : N.Flow) (hy : y ∈ N.feasible) :
    (1 - β) * ∑ ip, τ x ip * x ip ≤ α * ∑ ip, τ y ip * y ip +
        ∑ j, price j * (Inst.totalExt (Inst.constExt g0) j y - Inst.totalExt (Inst.constExt g0) j x) ∧
      ((∀ j, 0 ≤ price j) →
        (∀ j, Inst.totalExt (Inst.constExt g0) j y ≤ Inst.totalExt (Inst.constExt g0) j x) →
        ∑ ip, τ x ip * x ip ≤ α / (1 - β) * ∑ ip, τ y ip * y ip) := by sorry

end CarbonPricingTraffic
