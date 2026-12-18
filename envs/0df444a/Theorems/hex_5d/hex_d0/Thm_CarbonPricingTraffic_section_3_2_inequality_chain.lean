-- Prove2me | Theorems.hex_5d.hex_d0.Thm_CarbonPricingTraffic_section_3_2_inequality_chain
-- name    : CarbonPricingTraffic.section_3_2_inequality_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:35:45.364577+00:00
-- url     : https://prove2.me/theorems/5dd02e74-77d1-5ab5-bfd3-5c2466ca6870
-- title:
--   $\mathrm{PoS}(\mathcal C)\le\sigma(\mathcal C)\le R(\mathcal C)$ and $\mathrm{PoA}(\mathcal C)\le R(\mathcal C)$
-- statement:
--   Let $\mathcal C$ be a class of continuous functions $c:F\to\mathbb R^{\mathcal P}_{\ge0}$. Write
--
--   1. $\mathrm{PoS}(\mathcal C)$ for its price of stability;
--   2. $\sigma(\mathcal C)$ for its implementability factor, the least factor by which every strictly feasible budget must be scaled to become implementable when externalities are drawn from $\mathcal C$;
--   3. $R(\mathcal C)=\sup_{c\in\mathcal C}\inf\{\alpha/(1-\beta): c\text{ is }(\alpha,\beta)\text{-smooth}\}$ for its smoothness bound;
--   4. $\mathrm{PoA}(\mathcal C)$ for the supremum of $\langle\tau(x),x\rangle/\langle\tau(y),y\rangle$ over all instances with $\tau\in\mathcal C$, Wardrop equilibria $x$ of $\tau$ and feasible flows $y$ with $\langle\tau(y),y\rangle>0$.
--
--   Then
--   $$
--   \mathrm{PoS}(\mathcal C)\le\sigma(\mathcal C)\le R(\mathcal C),\qquad \mathrm{PoS}(\mathcal C)\le R(\mathcal C),\qquad \mathrm{PoA}(\mathcal C)\le R(\mathcal C).
--   $$
--
--   This collects the inequalities that the paper summarizes in its diagram at the beginning of p. 17. Together they show that the implementability factor is sandwiched between the price of stability and the smoothness bound, in parallel with the price of anarchy.
--
--   **Formalization Note** All quantities take values in $[0,\infty]$. The price of anarchy is written out as a supremum of ratios, restricted to comparison flows of positive total travel time. The inequality $\mathrm{PoS}\le\mathrm{PoA}$ of the diagram is not included.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 17, diagram of inequalities at the start of the page (summarizing Corollary 3.2, Proposition 3.1 and p. 14)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **The chain of inequalities of Section 3.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 17, first display: "we proved the following
inequalities for every class `C` of continuous functions"). For every class `C` of continuous
functions `c : F → ℝ^P_{≥0}`: `PoS(C) ≤ σ(C) ≤ R(C)`, and the price of anarchy, i.e. the supremum of
`⟨τ(x), x⟩ / ⟨τ(y), y⟩` over instances with `τ ∈ C`, Wardrop equilibria `x` of `τ` and feasible
flows `y` of positive total travel time, is at most `R(C)`. -/
theorem section_3_2_inequality_chain (C : FunctionClass) (hC : IsContinuousClass C) :
    priceOfStability C ≤ implementabilityFactor C ∧
    implementabilityFactor C ≤ smoothnessBound C ∧
    priceOfStability C ≤ smoothnessBound C ∧
    (⨆ (N : Inst) (τ : N.Flow → N.Flow) (_ : C N τ) (x : N.Flow) (_ : N.IsWardrop τ x)
        (y : N.Flow) (_ : y ∈ N.feasible) (_ : 0 < totalTravel τ y),
        ENNReal.ofReal (totalTravel τ x) / ENNReal.ofReal (totalTravel τ y)) ≤ smoothnessBound C := by sorry

end CarbonPricingTraffic
