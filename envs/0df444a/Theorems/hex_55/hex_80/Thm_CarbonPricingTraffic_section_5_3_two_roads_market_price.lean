-- Prove2me | Theorems.hex_55.hex_80.Thm_CarbonPricingTraffic_section_5_3_two_roads_market_price
-- name    : CarbonPricingTraffic.section_5_3_two_roads_market_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:40:16.47866+00:00
-- url     : https://prove2.me/theorems/5580802f-8f9c-5b85-8a05-20b291b8b554
-- title:
--   Two parallel affine roads: the market price of a credit scheme is unique, in closed form
-- statement:
--   In a tradable credit scheme (Section 5.3), a supply of $B$ credits is issued and every user of road $p$ must hold $g_p$ credits. A **market equilibrium** is a pair $(x,t)$ of a flow and a credit price $t\ge0$ such that $x$ is a Wardrop equilibrium at price $t$, the market clears ($G(x)\le B$), and complementary slackness holds ($t\,(G(x)-B)=0$). Theorem 5.3 computes the interval of all market equilibrium prices. For two parallel affine roads, the interval is a single point given in closed form.
--
--   One commodity with demand $D>0$ chooses between
--
--   1. a road with travel time $a_1z+b_1$ and credit charge $g_1$, and
--   2. a road with travel time $a_2z+b_2$ and credit charge $g_2<g_1$,
--
--   with $a_1,a_2>0$. Let $\Delta=g_1-g_2$. For every credit supply $B$ with $g_2D<B<g_1D$, the market equilibrium prices form exactly the singleton
--   $$\Bigl\{\max\Bigl\{0,\ \frac{b_2-b_1+a_2D-(a_1+a_2)\,\frac{B-g_2D}{\Delta}}{\Delta}\Bigr\}\Bigr\}.$$
--
--   So the credit price is uniquely determined and equals the minimal price implementing the budget $B$ from Theorem 5.2. Strictly inside the feasible range of supplies there is no interval of market prices. Nontrivial intervals can only occur at the boundary supply $B=g_2D$, or in larger networks.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33-35 (market equilibria of tradable credit schemes; Theorem 5.3, interval of market equilibrium prices); Theorem 5.2, p. 32

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Theorem 5.3 in closed form for two parallel affine roads: the credit price is unique**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 5.3, pp. 33–35: market equilibria of a tradable credit scheme and Theorem 5.3, the interval
of all market equilibrium prices). One commodity with demand `D > 0` chooses between a road with
travel time `a₁ z + b₁` and credit charge `g₁` and a road with travel time `a₂ z + b₂` and credit
charge `g₂ < g₁` (`a₁, a₂ > 0`). For every credit supply `B` with `g₂ D < B < g₁ D`, the set of market
equilibrium prices is the single point
`max 0 ((b₂ − b₁ + a₂ D − (a₁ + a₂)(B − g₂ D)/Δ)/Δ)` with `Δ = g₁ − g₂`, i.e. the minimal price of
Theorem 5.2. -/
theorem section_5_3_two_roads_market_price (a₁ a₂ b₁ b₂ g₁ g₂ D : ℝ) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hg : g₂ < g₁) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then a₁ * x ⟨(), 0⟩ + b₁ else a₂ * x ⟨(), 1⟩ + b₂
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then g₁ else g₂
    ∀ B : ℝ, g₂ * D < B → B < g₁ * D →
      {t : ℝ | N.IsMarketEqPrice τ g0 B t} =
        {max 0 ((b₂ - b₁ + a₂ * D - (a₁ + a₂) * ((B - g₂ * D) / (g₁ - g₂))) / (g₁ - g₂))} := by sorry

end CarbonPricingTraffic
