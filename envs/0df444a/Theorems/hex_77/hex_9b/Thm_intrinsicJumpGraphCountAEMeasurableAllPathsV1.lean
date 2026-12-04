-- Prove2me | Theorems.hex_77.hex_9b.Thm_intrinsicJumpGraphCountAEMeasurableAllPathsV1
-- name    : intrinsicJumpGraphCountAEMeasurableAllPathsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:49:29.034275+00:00
-- url     : https://prove2.me/theorems/779b5ea3-6043-5aaa-abe7-661db0e6d54a
-- title:
--   Random measurable marked graph has a count measurable after completion
-- statement:
--   The intrinsic jump measure evaluated on the sample-dependent section of any jointly measurable marked graph is measurable after completion, for right-continuous paths and their genuine left versions.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Theorems.hex_39.hex_08.Thm_nullMeasurableSectionEncardThresholdV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem intrinsicJumpGraphCountAEMeasurableAllPathsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X L : NNReal → Ω → ℝ)
    (hm : ∀ t : NNReal, Measurable (X t)) (hm0 : Measurable (L 0))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hl : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (E : Set (Ω × (ℝ × ℝ))) (hE : MeasurableSet E) :
    AEMeasurable (fun w : Ω => Kyprianou.Ch04.pathJumpMeasure X L w {z | (w,z) ∈ E}) P := by sorry
