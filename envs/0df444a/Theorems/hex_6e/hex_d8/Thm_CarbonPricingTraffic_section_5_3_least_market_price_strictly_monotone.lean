-- Prove2me | Theorems.hex_6e.hex_d8.Thm_CarbonPricingTraffic_section_5_3_least_market_price_strictly_monotone
-- name    : CarbonPricingTraffic.section_5_3_least_market_price_strictly_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:10:14.35605+00:00
-- url     : https://prove2.me/theorems/6ed87e1b-8311-50bf-a0b8-b0fad95eb1d4
-- title:
--   Least market-equilibrium price equals the minimal implementing price (strictly monotone travel times)
-- statement:
--   Consider a tradable credit scheme $(B,g^1)$ with $B$ credits and a constant charge $g^1_{i,p}$ per unit of flow on path $p$ of commodity $i$, so a flow $x$ uses $G(x)=\sum_{i,p}g^1_{i,p}x_{i,p}$ credits. A pair $(x,t)$ is a **market equilibrium** if
--   $$t\ge0,\qquad x\in\mathrm{WE}(t),\qquad G(x)\le B,\qquad t\,\bigl(G(x)-B\bigr)=0,$$
--   and $t$ is then a **market-equilibrium price**.
--
--   Let the travel times $\tau$ be continuous and **strictly monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle>0\qquad\text{for all distinct }x,y\in F,$$
--   and suppose some price $t_0\ge0$ has a Wardrop equilibrium $x\in\mathrm{WE}(t_0)$ with $G(x)\le B$. Then there is a price $t^\star\in[0,t_0]$ such that:
--
--   1. $t^\star$ is a market-equilibrium price, and there is exactly one flow $x^\star$ for which $(x^\star,t^\star)$ is a market equilibrium.
--   2. Every market-equilibrium price $t$ satisfies $t\ge t^\star$.
--
--   So the least market-equilibrium price exists and coincides with the minimal price at which an equilibrium respects the budget. In Section 4.3 this minimal price is the target of a binary search, and in Section 5.3 market equilibria are the outcomes of a tradable credit scheme. The result identifies the two: a regulator who taxes at the minimal implementing price reproduces the cheapest market outcome of the credit scheme.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (tradable credit schemes, market equilibrium, pp. 33-34) and Section 4.3, paragraph after Remark 4.1, p. 25 (minimal price), for strictly monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **The minimal implementing price is the least market-equilibrium price** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3,
tradable credit schemes and market equilibria, pp. 33–34, combined with the binary search for the
minimal price after Remark 4.1, p. 25, for strictly monotone travel times). Let `τ` be continuous
and strictly monotone on `F`, let `g1` be constant charges and let some price `t₀ ≥ 0` have an
equilibrium respecting `B`. Then there is a price `t⋆ ∈ [0, t₀]` that is a market-equilibrium price
of `(B, g1)` with a unique market-equilibrium flow, and every market-equilibrium price is at least
`t⋆`. -/
theorem section_5_3_least_market_price_strictly_monotone (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g1 : N.Path → ℝ) (B t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hB : ∃ x ∈ N.WE1 τ g1 t₀, N.G1 g1 x ≤ B) :
    ∃ ts : ℝ, 0 ≤ ts ∧ ts ≤ t₀ ∧ (∃! x, N.IsMarketEquilibrium τ g1 B x ts) ∧
      ∀ t, N.IsMarketEqPrice τ g1 B t → ts ≤ t := by sorry

end CarbonPricingTraffic
