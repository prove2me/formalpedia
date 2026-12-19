-- Prove2me | Theorems.hex_8b.hex_75.Thm_CarbonPricingTraffic_section_7_banking_shadow_price
-- name    : CarbonPricingTraffic.section_7_banking_shadow_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:59.211635+00:00
-- url     : https://prove2.me/theorems/8b751cc1-a497-5196-8d32-8e04aa45518b
-- title:
--   Banking price is the shadow price of the aggregate cap; tighter caps have higher prices
-- statement:
--   This theorem interprets the uniform credit price of an intertemporal credit market with banking as the shadow price of the aggregate emission cap. It is the banking analogue of the abatement-cost inequalities in the proof of Lemma 4.1, and it addresses the dynamic-traffic outlook of Section 7.
--
--   Let $S$ be a finite set of periods. In period $s$ the traffic is a static instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ with a convex potential $\Phi_s$ (Definition 4.1), and constant emission factors $g_s$, with $G_s(y)=\sum_qg_{s,q}y_q$. Call a pair $(x,t)$, where $x=(x_s)_{s\in S}$ and $t\in\mathbb R$, a **banking equilibrium for the cap $B$** if
--   $$t\ge0,\qquad x_s\in WE_s(t)\ \ \text{for all }s,\qquad\sum_sG_s(x_s)\le B,\qquad t\Bigl(B-\sum_sG_s(x_s)\Bigr)=0 .$$
--
--   1. **Shadow price.** If $(x,t)$ is a banking equilibrium for $B$, then every feasible family $(y_s)$ with $\sum_sG_s(y_s)\le B'$ satisfies
--   $$\sum_s\Phi_s(x_s)-t\,(B'-B)\ \le\ \sum_s\Phi_s(y_s).$$
--   Relaxing the cap from $B$ to $B'$ lowers the least attainable total potential by at most $t(B'-B)$; tightening it raises that potential by at least $t(B-B')$.
--   2. **Comparative statics.** If $(x^1,t_1)$ and $(x^2,t_2)$ are banking equilibria for $B_1$ and $B_2$, then
--   $$t_2\,(B_2-B_1)\ \le\ \sum_s\Phi_s(x^1_s)-\sum_s\Phi_s(x^2_s)\ \le\ t_1\,(B_2-B_1).$$
--   In particular, $B_1<B_2$ implies $t_2\le t_1$: a tighter aggregate cap never comes with a lower banking price.
--
--   Equivalently, the banking price is a supergradient of the cap's value function, in line with the usual reading of an emission price as the marginal abatement cost.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); proof of Lemma 4.1, p. 25 (abatement-cost inequalities); Proposition 4.1, p. 18; Section 5.3, p. 33

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Banking price as shadow price of the aggregate cap** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, dynamic traffic;
the abatement-cost inequalities of the proof of Lemma 4.1, p. 25; market equilibria of Section 5.3,
p. 33). Periods `s ∈ S` are static instances `N_s` whose travel times have convex potentials
`Φ_s`, with constant emission factors `g_s`. Call `(x, t)` a banking equilibrium for the cap `B` if
`t ≥ 0`, `x_s ∈ WE_s(t)` for all `s`, `∑_s G_s(x_s) ≤ B` and `t (B − ∑_s G_s(x_s)) = 0`. Then
1. for a banking equilibrium `(x, t)` for `B`, every feasible family `y` with `∑_s G_s(y_s) ≤ B'`
   satisfies `∑_s Φ_s(x_s) − t (B' − B) ≤ ∑_s Φ_s(y_s)`: relaxing the cap by `B' − B` lowers the
   least total potential by at most `t (B' − B)`;
2. for banking equilibria `(x¹, t₁)` for `B₁` and `(x², t₂)` for `B₂`,
   `t₂ (B₂ − B₁) ≤ ∑_s Φ_s(x¹_s) − ∑_s Φ_s(x²_s) ≤ t₁ (B₂ − B₁)`, and if `B₁ < B₂` then `t₂ ≤ t₁`:
   a tighter aggregate cap never has a lower banking price. -/
theorem section_7_banking_shadow_price {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (Φ : ∀ s, (N s).Flow → ℝ)
    (hΦ : ∀ s, IsConvexPotential (N s).feasible (Φ s) (τ s)) (g0 : ∀ s, (N s).Path → ℝ) :
    let BE : ℝ → (∀ s, (N s).Flow) → ℝ → Prop := fun B x t =>
      0 ≤ t ∧ (∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) t) ∧ ∑ s, (N s).G1 (g0 s) (x s) ≤ B ∧
        t * (B - ∑ s, (N s).G1 (g0 s) (x s)) = 0
    (∀ B t x, BE B x t → ∀ (B' : ℝ) (y : ∀ s, (N s).Flow), (∀ s, y s ∈ (N s).feasible) →
      ∑ s, (N s).G1 (g0 s) (y s) ≤ B' → ∑ s, Φ s (x s) - t * (B' - B) ≤ ∑ s, Φ s (y s)) ∧
    (∀ B₁ B₂ t₁ t₂ x₁ x₂, BE B₁ x₁ t₁ → BE B₂ x₂ t₂ →
      t₂ * (B₂ - B₁) ≤ ∑ s, Φ s (x₁ s) - ∑ s, Φ s (x₂ s) ∧
      ∑ s, Φ s (x₁ s) - ∑ s, Φ s (x₂ s) ≤ t₁ * (B₂ - B₁) ∧ (B₁ < B₂ → t₂ ≤ t₁)) := by sorry

end CarbonPricingTraffic
