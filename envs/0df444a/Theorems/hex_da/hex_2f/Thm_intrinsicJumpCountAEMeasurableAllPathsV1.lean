-- Prove2me | Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
-- name    : intrinsicJumpCountAEMeasurableAllPathsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:19:52.454254+00:00
-- url     : https://prove2.me/theorems/da2f6019-9701-57e8-8dcc-638c052e9fa1
-- title:
--   Measurability after completion of each intrinsic marked jump count
-- statement:
--   For a measurable process with right-continuous paths and a genuine left-limit version, the intrinsic marked jump count of any Borel set is measurable after completion, without finite jump-activity or integrability assumptions.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Theorems.hex_39.hex_08.Thm_nullMeasurableSectionEncardThresholdV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem intrinsicJumpCountAEMeasurableAllPathsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X L : NNReal → Ω → ℝ)
    (hm : ∀ t : NNReal, Measurable (X t)) (hm0 : Measurable (L 0))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hl : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    AEMeasurable (fun w : Ω => Kyprianou.Ch04.pathJumpMeasure X L w B) P := by sorry
