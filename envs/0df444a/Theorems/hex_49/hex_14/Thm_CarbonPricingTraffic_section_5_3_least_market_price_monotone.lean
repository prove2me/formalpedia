-- Prove2me | Theorems.hex_49.hex_14.Thm_CarbonPricingTraffic_section_5_3_least_market_price_monotone
-- name    : CarbonPricingTraffic.section_5_3_least_market_price_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:02:43.204616+00:00
-- url     : https://prove2.me/theorems/4914099a-74e7-53f2-bfcb-616c9a99c513
-- title:
--   Least market-equilibrium price for monotone travel times
-- statement:
--   Consider a tradable credit scheme $(B,g^0)$ with a single externality class and constant charges $g^0_{i,p}$, so $G(x)=\sum_{i,p}g^0_{i,p}x_{i,p}$. A price $t$ is a **market-equilibrium price** if some flow $x$ satisfies
--   $$t\ge0,\qquad x\in\mathrm{WE}(t),\qquad G(x)\le B,\qquad t\,\bigl(G(x)-B\bigr)=0 .$$
--   Let the travel times $\tau$ be continuous and **monotone** on the set $F$ of feasible flows, and suppose some price $t_0\ge0$ has an equilibrium $x\in\mathrm{WE}(t_0)$ with $G(x)\le B$. Then there is a price $t^\star\in[0,t_0]$ such that:
--
--   1. $t^\star$ is a market-equilibrium price;
--   2. every market-equilibrium price $t$ satisfies $t\ge t^\star$;
--   3. for every $t\in[0,t^\star)$, no equilibrium respects the budget: $G(x)>B$ for all $x\in\mathrm{WE}(t)$.
--
--   So the least market-equilibrium price exists and equals the minimal price at which some equilibrium respects the budget. In the proof of Theorem 5.3 the paper computes the lower end of the interval of market prices for separable piecewise-affine travel times as the minimal price of Section 5.2. This result establishes the same identification for all continuous monotone travel times. Equilibria need not be unique here, and at $t^\star$ a market-clearing equilibrium is found inside the convex set $\mathrm{WE}(t^\star)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (market equilibria, pp. 33-34) and proof of Theorem 5.3, p. 35 (lower end of the market-price interval via the minimal price); for continuous monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **The least market-equilibrium price for monotone travel times** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34, and
the proof of Theorem 5.3, p. 35, where the lower end of the market-price interval is the minimal
price found by the binary search of Section 5.2; here for continuous monotone travel times instead
of separable piecewise-affine ones). Let `τ` be continuous and monotone on `F`, let a single
externality class have constant factors `g0`, and suppose some price `t₀ ≥ 0` has an equilibrium
respecting `B`. Then there is a price `t⋆ ∈ [0, t₀]` such that `t⋆` is a market-equilibrium price
of `(B, g0)`, every market-equilibrium price is at least `t⋆`, and no equilibrium at a price in
`[0, t⋆)` respects `B`. -/
theorem section_5_3_least_market_price_monotone (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (B t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hB : ∃ x ∈ N.WE1 τ g0 t₀, N.G1 g0 x ≤ B) :
    ∃ ts : ℝ, 0 ≤ ts ∧ ts ≤ t₀ ∧ N.IsMarketEqPrice τ g0 B ts ∧
      (∀ t, N.IsMarketEqPrice τ g0 B t → ts ≤ t) ∧
      (∀ t, 0 ≤ t → t < ts → ∀ x ∈ N.WE1 τ g0 t, B < N.G1 g0 x) := by sorry

end CarbonPricingTraffic
