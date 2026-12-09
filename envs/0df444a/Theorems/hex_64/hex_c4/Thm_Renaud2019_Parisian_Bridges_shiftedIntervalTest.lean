-- Prove2me | Theorems.hex_64.hex_c4.Thm_Renaud2019_Parisian_Bridges_shiftedIntervalTest
-- name    : Renaud2019.Parisian.Bridges.shiftedIntervalTest
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:28:27.162575+00:00
-- url     : https://prove2.me/theorems/64c415ba-a6f9-5d55-aca9-6227a0ff358d
-- title:
--   Two-sided discounted potential tested on nonnegative reserves
-- statement:
--   Translate Chapter 8's finite interval potential and use the exact clock correspondence and test-function integration.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_3e.hex_93.Thm_Renaud2019_Parisian_Bridges_intervalResolventTransfer
import Theorems.hex_6e.hex_25.Thm_Renaud2019_Parisian_Bridges_weightedKilledMeasureTransfer
import Theorems.hex_40.hex_8b.Thm_Renaud2019_Parisian_Bridges_chapterEightClocks
import Theorems.hex_9e.hex_66.Thm_Renaud2019_Parisian_Bridges_translateDensityWindow
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.shiftedIntervalTest {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r : ℝ) (hr : 0 < r)
    (W : ℝ → ℝ) (hW : IsScaleFunction L r W) (hmW : Measurable W)
    (a x d : ℝ) (hd : 0 ≤ d) (ha : 0 < a+d) (hxd : 0 ≤ x+d) (hxa : x ≤ a)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let T := firstUp L x a
    let A := twoSidedExitDownTimeCorrected L (-(x+d))
    let c := W (x+d)/W (a+d)
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-r*(t:ℝ))) *
      (∫⁻ w, (if (t:ℝ≥0∞) < A w ∧ (t:ℝ≥0∞) < T w ∧ 0 ≤ x+L.X t w
        then F (x+L.X t w) else 0) ∂P) ∂positiveTimeLebesgue) =
        ∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (c*W (a-y)-W (x-y))*F y := by sorry
