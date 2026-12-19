-- Prove2me | Theorems.hex_b0.hex_21.Thm_CarbonPricingTraffic_section_7_elastic_demand_separable_monotone
-- name    : CarbonPricingTraffic.section_7_elastic_demand_separable_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:30:50.1629+00:00
-- url     : https://prove2.me/theorems/b021179d-c7ff-5c92-a0b6-8b398c98d4f5
-- title:
--   Elastic demand on path-separable networks: carbon prices never raise road demand
-- statement:
--   Section 7 of the paper proposes extending the model to elastic road demand. In Braess' network, a carbon price can increase the number of road trips (`section_7_elastic_braess_more_trips`). This theorem shows that this cannot happen when travel times are path-separable, for example when each commodity chooses among parallel routes. There, a higher carbon price never raises road demand and never lowers the equilibrium generalized cost.
--
--   Consider commodities $i$ with path sets $\mathcal P_i$. Each path $p$ has its own travel-time function $t_p(x_p)$, nondecreasing on $[0,\infty)$, and a nonnegative emission factor $g_p\ge0$. At carbon price $s$, the priced cost of path $p$ is $c^s_p(x)=t_p(x_p)+s\,g_p$, and the equilibrium cost of commodity $i$ is $\pi^s_i(x)=\min_{p\in\mathcal P_i}c^s_p(x)$. Each commodity has a strictly decreasing demand function $D_i$.
--
--   Let $t_1\le t_2$. Let $x$ be an elastic-demand equilibrium at price $t_1$: a Wardrop equilibrium for demands $d^1$ (all positive) with $d^1_i=D_i(\pi^{t_1}_i(x))$. Let $y$ be one at price $t_2$, with demands $d^2_i=D_i(\pi^{t_2}_i(y))$. Then, for every commodity $i$,
--
--   $$
--   d^2_i\le d^1_i\qquad\text{and}\qquad \pi^{t_1}_i(x)\le\pi^{t_2}_i(y).
--   $$
--
--   So in path-separable networks, the demand response to carbon pricing always has the expected sign. Braess-type interactions between paths are the only source of the opposite effect.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), pp. 39-40: elastic road demand, observed demand elasticities; Definition 2.1 (p. 9)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Elastic demand on path-separable networks: a carbon price never raises road demand**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, pp. 39–40: games with elastic road demand and observed demand
elasticities; Definition 2.1, p. 9). Let every path have its own travel-time function
`t_p(x_p)`, nondecreasing on `[0, ∞)` (e.g. parallel routes per commodity), let the externality
factors be nonnegative constants `g0 ≥ 0`, and let every commodity have a strictly decreasing
demand function `D_i`. Let `x` be an elastic-demand equilibrium at the price `t₁` (a Wardrop
equilibrium for demands `d₁` with `d₁_i = D_i(π_i(x))`, `π_i` the minimum priced path cost) and
`y` one at a higher price `t₂ ≥ t₁` (demands `d₂`). Then for every commodity `i` the road
demand does not increase, `d₂_i ≤ d₁_i`, and the equilibrium generalized cost does not fall,
`π_i(x) ≤ π_i(y)`. -/
theorem section_7_elastic_demand_separable_monotone (N : Inst) (t : N.Path → ℝ → ℝ)
    (ht : ∀ ip, MonotoneOn (t ip) (Set.Ici 0)) (g0 : N.Path → ℝ) (hg : ∀ ip, 0 ≤ g0 ip)
    (D : N.I → ℝ → ℝ) (hD : ∀ i, StrictAnti (D i)) (t₁ t₂ : ℝ) (h12 : t₁ ≤ t₂)
    (d₁ d₂ : N.I → ℝ) (h₁ : ∀ i, 0 < d₁ i) (h₂ : ∀ i, 0 < d₂ i) :
    let N₁ : Inst := { N with d := d₁, d_pos := h₁ }
    let N₂ : Inst := { N with d := d₂, d_pos := h₂ }
    let c : ℝ → N.Flow → N.Flow := fun s x ip => t ip (x ip) + s * g0 ip
    let π : ℝ → N.Flow → N.I → ℝ := fun s z i => Finset.univ.inf' Finset.univ_nonempty
      (fun p : N.P i => c s z ⟨i, p⟩)
    ∀ x y : N.Flow, N₁.IsWardrop (c t₁) x → N₂.IsWardrop (c t₂) y →
      (∀ i, d₁ i = D i (π t₁ x i)) → (∀ i, d₂ i = D i (π t₂ y i)) →
      ∀ i, d₂ i ≤ d₁ i ∧ π t₁ x i ≤ π t₂ y i := by sorry

end CarbonPricingTraffic
