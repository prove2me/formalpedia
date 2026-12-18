-- Prove2me | Theorems.hex_96.hex_d1.Thm_CarbonPricingTraffic_section_7_cost_effective_abatement
-- name    : CarbonPricingTraffic.section_7_cost_effective_abatement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:41:46.801126+00:00
-- url     : https://prove2.me/theorems/96d19dbf-0759-514b-a9f8-09266fefc5d5
-- title:
--   Carbon-priced equilibria are $\alpha/(1-\beta)$-optimal for the emission level they reach
-- statement:
--   Let $\tau$ be $(\alpha,\beta)$-smooth on the set $F$ of feasible flows (Definition 3.1). Let the single externality class have constant factors $g_{i,p}$ and total externality $G(x)=\sum_{i,p}g_{i,p}x_{i,p}$. Write $T(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}$ for the total travel time, and let $x\in\mathrm{WE}(t)$ be a Wardrop equilibrium under the price $t$. Then for every feasible flow $y$,
--   $$(1-\beta)\,T(x)\le\alpha\,T(y)+t\bigl(G(y)-G(x)\bigr).$$
--   In particular, if $t\ge0$, then
--   $$T(x)\le\frac{\alpha}{1-\beta}\,T(y)\qquad\text{for every feasible }y\text{ with }G(y)\le G(x).$$
--
--   Carbon pricing is therefore **cost-effective up to the price-of-anarchy factor**. Whatever emission level $G(x(t))$ the price reaches, no feasible flow reaches that level (or a lower one) with total travel time below $\frac{1-\beta}{\alpha}T(x(t))$. For affine travel times the factor is $4/3$. This quantifies the conclusion's observation that moderate prices capture much of the emission benefit while avoiding the largest travel-time costs.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 39 (moderate prices capture emission benefit while avoiding largest travel-time costs); Definition 3.1 and PoA bound, p. 14

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Carbon-priced equilibria are near-optimal for the emission level they reach** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7,
p. 39: "moderate prices may capture a large part of the available emission benefit while avoiding
the largest travel-time costs", quantified with the smoothness argument of Definition 3.1, p. 14).
Let `τ` be `(α, β)`-smooth, let the single externality have constant factors `g0`, and let
`x ∈ WE(t)`. Then for every feasible flow `y`,
`(1 − β) ⟨τ(x), x⟩ ≤ α ⟨τ(y), y⟩ + t (G(y) − G(x))`. In particular, if `t ≥ 0`, then
`⟨τ(x), x⟩ ≤ α/(1 − β) · ⟨τ(y), y⟩` for every feasible `y` emitting at most `G(y) ≤ G(x)`: among
all flows reaching the emission level of `x`, the equilibrium `x` is `α/(1 − β)`-optimal in total
travel time. -/
theorem section_7_cost_effective_abatement (N : Inst) (τ : N.Flow → N.Flow) (α β : ℝ)
    (hs : IsSmooth N τ α β) (g0 : N.Path → ℝ) (t : ℝ) (x : N.Flow) (hx : x ∈ N.WE1 τ g0 t)
    (y : N.Flow) (hy : y ∈ N.feasible) :
    (1 - β) * ∑ ip, τ x ip * x ip ≤ α * ∑ ip, τ y ip * y ip + t * (N.G1 g0 y - N.G1 g0 x) ∧
      (0 ≤ t → N.G1 g0 y ≤ N.G1 g0 x → ∑ ip, τ x ip * x ip ≤ α / (1 - β) * ∑ ip, τ y ip * y ip) := by sorry

end CarbonPricingTraffic
