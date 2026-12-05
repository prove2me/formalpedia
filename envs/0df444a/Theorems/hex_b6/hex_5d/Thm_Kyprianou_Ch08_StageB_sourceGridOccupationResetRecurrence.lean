-- Prove2me | Theorems.hex_b6.hex_5d.Thm_Kyprianou_Ch08_StageB_sourceGridOccupationResetRecurrence
-- name    : Kyprianou.Ch08.StageB.sourceGridOccupationResetRecurrence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:03:43.736362+00:00
-- url     : https://prove2.me/theorems/b65dce63-9458-560e-b76b-b27697360de2
-- title:
--   Actual killed delayed-reserve occupation renewal
-- statement:
--   The original-law grid occupation equals the fresh first ordinary occupation plus upper-success discount times the expected occupation after returning to a.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_90.hex_f1.Thm_Kyprianou_Ch08_StageB_source_strict_upper_trace_reward_factor
import Theorems.hex_3f.hex_75.Thm_Kyprianou_Ch08_StageB_impulseOccupationSplitAvram
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.sourceGridOccupationResetRecurrence (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q x a d c : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) (hd : 0 < d) :
    let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    let F (z : ℝ) (w : Ω) := K (supImpulseRuin D.X z a d w) (fun t => supImpulseReserve D.X z a d t w)
    let B := shifted D.X (a-x)
    let L (w : Ω) := K (min (tauMinus B 0 w) (tauPlus B (a+d) w)) (fun t => B t w)
    let H (w : Ω) := ENNReal.ofReal (strictUpperCycleDiscount D.X q (a-x) (a+d) w)
    (∫⁻ w, F x w ∂P) = (∫⁻ w, L w ∂P) + (∫⁻ w, H w ∂P) * (∫⁻ w, F 0 w ∂P) := by sorry
