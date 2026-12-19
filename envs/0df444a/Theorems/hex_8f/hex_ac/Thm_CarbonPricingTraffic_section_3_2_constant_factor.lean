-- Prove2me | Theorems.hex_8f.hex_ac.Thm_CarbonPricingTraffic_section_3_2_constant_factor
-- name    : CarbonPricingTraffic.section_3_2_constant_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:08:19.415971+00:00
-- url     : https://prove2.me/theorems/8fac45ee-feb9-5ea2-bec5-37c7dacd9cb6
-- title:
--   Constant externalities: $\mathrm{PoS}=\sigma=R=1$
-- statement:
--   Let $\mathcal C_{\mathrm{const}}$ be the class (over all instances) of constant functions $c(x)=g^0$ with $g^0\in\mathbb R^P_{\ge0}$. Then
--   $$
--   \mathrm{PoS}(\mathcal C_{\mathrm{const}})=\sigma(\mathcal C_{\mathrm{const}})=R(\mathcal C_{\mathrm{const}})=1 .
--   $$
--   Here PoS is the price of stability, $\sigma$ the implementability factor, and $R$ the smoothness bound of Section 3.2.
--
--   This places Theorem 3.2 (for constant externalities, every feasible budget is implementable) within the framework of Section 3.2. For constant externalities, strictly feasible budgets need no relaxation, since every constant function is $(1,0)$-smooth. Conversely, no class of continuous functions can have implementability factor below its price of stability, which here equals $1$.
--
--   **Citation note.** The page reference in the Lean docstring is off; the correct reference is Theorem 3.2 (p. 11) of arXiv:2508.09280v2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.2 (p. 11) and Section 3.2 (pp. 14-17: Corollary 3.2, Proposition 3.1)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Constant externalities: `PoS = σ = R = 1`** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.2, p. 13, in the language of Section 3.2,
pp. 14–17: Corollary 3.2, Proposition 3.1 and the chain `PoS(C) ≤ σ(C) ≤ R(C)`). Let `C_const` be the
class of constant functions `c(x) = g0` with `g0 ≥ 0`. Then its price of stability, its
implementability factor and its smoothness bound all equal `1`: strictly feasible budgets need no
relaxation, and no class can do better. -/
theorem section_3_2_constant_factor :
    let C : FunctionClass := fun N c => ∃ g0 : N.Flow, (∀ ip, 0 ≤ g0 ip) ∧ c = fun _ => g0
    priceOfStability C = 1 ∧ implementabilityFactor C = 1 ∧ smoothnessBound C = 1 := by sorry

end CarbonPricingTraffic
