-- Prove2me | Theorems.hex_7b.hex_61.Thm_Renaud2019_Parisian_Bridges_runningSupDiscountBound
-- name    : Renaud2019.Parisian.Bridges.runningSupDiscountBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:56:18.60012+00:00
-- url     : https://prove2.me/theorems/7b612df7-c96e-5c6f-98c8-346a07973e44
-- title:
--   Running-supremum discounted payment bound
-- statement:
--   Apply the running record mesh inequality and sum the exact upward first-passage factors using a geometric series.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_b8.hex_fb.Thm_Renaud2019_Parisian_Bridges_geometricRecordBound
import Theorems.hex_67.hex_af.Thm_AvramDividend_Classical_runningSup_full_stopped_reward_le_killed_record_tsum
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.runningSupDiscountBound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) (hroot : 0 < phi L q) :
    (∫⁻ ω, ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q*t))
      ∂dividendMeasure (runningSup L) ω ∂P) ≤ ENNReal.ofReal (1/phi L q) := by sorry
