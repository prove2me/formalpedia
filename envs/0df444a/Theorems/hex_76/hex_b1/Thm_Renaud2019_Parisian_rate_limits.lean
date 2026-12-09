-- Prove2me | Theorems.hex_76.hex_b1.Thm_Renaud2019_Parisian_rate_limits
-- name    : Renaud2019.Parisian.rate_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:00:41.908019+00:00
-- url     : https://prove2.me/theorems/76b181c4-dbca-5fb7-9bdc-56ddc59be5e1
-- title:
--   Section 2: limits to no ruin and classical ruin
-- statement:
--   For a fixed admissible policy, as the Parisian rate decreases to zero its value tends to the no-ruin value. Whenever the no-ruin value of the fixed policy is finite, increasing the rate without bound yields the classical-ruin payoff, including the funded initial dividend. The finiteness hypothesis supplies the domination required for the decreasing-limit argument.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Section 2, Remark 2.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem rate_limits {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsParisianPolicy L x D) :
    Tendsto (fun p : ℝ => clockPolicyValue L p q x D) (𝓝[>] 0)
      (𝓝 (noRuinValue L q x D)) ∧
    (noRuinValue L q x D < ⊤ → Tendsto (fun p : ℝ => clockPolicyValue L p q x D) atTop
      (𝓝 (classicalPolicyValue L q x D))) := by
  sorry

end Renaud2019.Parisian
