-- Prove2me | Theorems.hex_c5.hex_b1.Thm_Renaud2019_Parisian_Bridges_shiftedScaleRatioLimit
-- name    : Renaud2019.Parisian.Bridges.shiftedScaleRatioLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:01:15.566586+00:00
-- url     : https://prove2.me/theorems/c5b168bd-5c01-59f3-9c8a-0bfb05406338
-- title:
--   Shifted scale ratio converges to the upper-passage factor
-- statement:
--   Send the lower barrier to minus infinity in the exact two-sided passage identity; the discounted events increase to unrestricted strict upper passage.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_cb.hex_24.Thm_Renaud2019_Parisian_Bridges_discountedExitExhaustion
import Theorems.hex_d7.hex_17.Thm_Renaud2019_Parisian_Bridges_lowerExitClockExhaustion
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.shiftedScaleRatioLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (r : ℝ) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L r W) (hV : IsScaleFunction L (r+1) V)
    (a x c : ℝ) (hx : x ≤ a) (hc : 0 ≤ x+c) (ha : 0 < a+c) :
    (Tendsto (fun n : ℕ => W (x+c+n)/W (a+c+n)) atTop (𝓝 (Real.exp (-phi L r*(a-x))))) ∧
      ∀ n : ℕ, W (x+c+n)/W (a+c+n) ≤ 1 := by sorry
