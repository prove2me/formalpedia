-- Prove2me | Theorems.hex_a5.hex_2e.Thm_CarbonPricingTraffic_section_6_2_two_roads_optimal_carbon_price
-- name    : CarbonPricingTraffic.section_6_2_two_roads_optimal_carbon_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:51:13.138585+00:00
-- url     : https://prove2.me/theorems/a52e042b-aeb6-5fad-8241-24a5c0569197
-- title:
--   Two affine roads: the socially optimal carbon price is σ/2 + (b₂−b₁)/(2Δ)
-- statement:
--   A uniform carbon price affects both emissions and congestion (Section 6.2). The price that minimizes the social cost $T+\sigma G$, with $\sigma$ the social cost of carbon, is therefore generally **not** $\sigma$ itself. For two parallel affine roads it can be given explicitly.
--
--   One commodity with demand $D>0$ chooses between
--
--   1. a road with travel time $a_1z+b_1$ and emission factor $g_1$, and
--   2. a road with travel time $a_2z+b_2$ and emission factor $g_2<g_1$,
--
--   with $a_1,a_2>0$. Let $T(x)=\sum_p\tau_p(x)x_p$ be the total travel time and $G(x)=g_1x_1+g_2x_2$ the total emission. For every $\sigma\in\mathbb R$, the uniform price
--   $$\lambda^\circ=\frac{\sigma}{2}+\frac{b_2-b_1}{2\,(g_1-g_2)}$$
--   implements the social optimum. Wardrop equilibria at price $\lambda^\circ$ exist, and every $x\in\mathrm{WE}(\lambda^\circ)$ satisfies
--   $$T(x)+\sigma G(x)\le T(y)+\sigma G(y)\qquad\text{for all feasible }y .$$
--
--   The optimal price combines half the social cost of carbon with a congestion correction. For $\sigma=0$ it is the price $\tfrac{b_2-b_1}{2(g_1-g_2)}$, which acts purely as a congestion toll: the double dividend of carbon pricing. Pricing carbon at exactly $\sigma$ is optimal only when $\sigma=(b_2-b_1)/(g_1-g_2)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, pp. 36-37 (emission and travel time as functions of the carbon price); Section 1.1, p. 7 (optimizing a weighted sum of travel times and the externality over all prices)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The socially optimal uniform carbon price on two parallel affine roads** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2,
pp. 36–37, total emission and total travel time as functions of the carbon price, and Section 1.1,
p. 7, optimizing "a weighted sum of travel times and the externality" over all prices). One commodity
with demand `D > 0` chooses between a road with travel time `a₁ z + b₁` and emission factor `g₁` and
a road with travel time `a₂ z + b₂` and emission factor `g₂ < g₁` (`a₁, a₂ > 0`). For a social cost
of carbon `σ`, the uniform price `λ° = σ/2 + (b₂ − b₁)/(2(g₁ − g₂))` implements the social optimum:
equilibria at `λ°` exist and every equilibrium minimizes `T + σ G` over all feasible flows, where
`T` is the total travel time and `G` the total emission. -/
theorem section_6_2_two_roads_optimal_carbon_price (a₁ a₂ b₁ b₂ g₁ g₂ D σ : ℝ) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hg : g₂ < g₁) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then a₁ * x ⟨(), 0⟩ + b₁ else a₂ * x ⟨(), 1⟩ + b₂
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then g₁ else g₂
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (N.WE1 τ g0 (σ / 2 + (b₂ - b₁) / (2 * (g₁ - g₂)))).Nonempty ∧
    ∀ x ∈ N.WE1 τ g0 (σ / 2 + (b₂ - b₁) / (2 * (g₁ - g₂))), ∀ y ∈ N.feasible,
      T x + σ * N.G1 g0 x ≤ T y + σ * N.G1 g0 y := by sorry

end CarbonPricingTraffic
