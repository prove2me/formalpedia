-- Prove2me | Theorems.hex_56.hex_68.Thm_Kyprianou_Ch08_StageB_discountedClock_right_limit_zero
-- name    : Kyprianou.Ch08.StageB.discountedClock_right_limit_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:34:17.22932+00:00
-- url     : https://prove2.me/theorems/56681e9b-0cfd-5220-9248-58704111bf0f
-- title:
--   Right continuity at zero of a discounted exit clock
-- statement:
--   For any almost-everywhere measurable extended nonnegative clock on a finite measure space, its expected discounted value converges from positive discounts to its exact zero-discount value.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.discountedClock_right_limit_zero {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → ℝ≥0∞) (hT : AEMeasurable T P) :
    Tendsto (fun q : ℝ => ∫ w, discountedAt q (T w) ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ w, discountedAt 0 (T w) ∂P)) := by sorry
