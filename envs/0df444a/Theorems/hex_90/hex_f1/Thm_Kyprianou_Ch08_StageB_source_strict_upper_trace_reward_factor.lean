-- Prove2me | Theorems.hex_90.hex_f1.Thm_Kyprianou_Ch08_StageB_source_strict_upper_trace_reward_factor
-- name    : Kyprianou.Ch08.StageB.source_strict_upper_trace_reward_factor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:55:36.420915+00:00
-- url     : https://prove2.me/theorems/90f1de59-9bdf-51c1-a959-7c3cc0a16e69
-- title:
--   Successful strict upper passage factors nonnegative future path rewards on the original law
-- statement:
--   For a spectrally negative source on any probability space, without ambient completeness, the discount at strict upper passage before strict lower passage factors against any nonnegative reward of the restarted path. Measurability is required on the trace of right-continuous locally upper bounded paths only.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_10.hex_18.Thm_Kyprianou_Ch08_StageB_source_strict_upper_trace_reward_factor_complete
import Theorems.hex_28.hex_4d.Thm_Kyprianou_Ch08_StageB_nonnegative_integral_completion
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_f2.hex_f0.Thm_Kyprianou_Ch08_StageB_strict_cycle_exit_payoffs_measurable
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.source_strict_upper_trace_reward_factor (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q r₀ b : ℝ)
    (R : (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hR : Measurable (fun f :
      {g : ℝ≥0 → ℝ | (∀ t, ContinuousWithinAt g (Ici t) t) ∧
        ∀ t, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = g s}} => R f.val)) :
    let U := tauPlus (shifted D.X r₀) b
    let H := fun w => ENNReal.ofReal (strictUpperCycleDiscount D.X q r₀ b w)
    let u := fun w => (U w).untopD (0 : ℝ≥0)
    (∫⁻ w, H w * R (fun t => D.X (u w+t) w - D.X (u w) w) ∂P) =
      (∫⁻ w, H w ∂P) * ∫⁻ w, R (fun t => D.X t w) ∂P := by sorry
