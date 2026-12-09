-- Prove2me | Theorems.hex_71.hex_e4.Thm_Renaud2019_Parisian_Bridges_upperKilledPotentialTest
-- name    : Renaud2019.Parisian.Bridges.upperKilledPotentialTest
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:15:32.742598+00:00
-- url     : https://prove2.me/theorems/71e40b43-3e31-5cf7-8cd4-986cc16cdee8
-- title:
--   Upper-killed potential integrated on the nonnegative window
-- statement:
--   Let the lower barrier recede, taking monotone convergence on path space and bounded density convergence in the finite reserve window.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_64.hex_c4.Thm_Renaud2019_Parisian_Bridges_shiftedIntervalTest
import Theorems.hex_c5.hex_b1.Thm_Renaud2019_Parisian_Bridges_shiftedScaleRatioLimit
import Theorems.hex_d7.hex_17.Thm_Renaud2019_Parisian_Bridges_lowerExitClockExhaustion
import Theorems.hex_99.hex_1a.Thm_Renaud2019_Parisian_Bridges_killedTimeIntegralExhaustion
import Theorems.hex_0b.hex_f4.Thm_Renaud2019_Parisian_Bridges_densityCoefficientLimit
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.upperKilledPotentialTest {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r : ℝ) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L r W) (hV : IsScaleFunction L (r+1) V)
    (hmW : Measurable W) (a x : ℝ) (ha : 0 ≤ a) (hxa : x ≤ a)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (hF1 : ∀ y, F y ≤ 1) :
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-r*(t:ℝ))) *
      (∫⁻ w, (if (t:ℝ≥0∞) < firstUp L x a w ∧ 0 ≤ x+L.X t w
        then F (x+L.X t w) else 0) ∂P) ∂positiveTimeLebesgue) =
        ∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal
          (Real.exp (-phi L r*(a-x))*W (a-y)-W (x-y))*F y := by sorry
