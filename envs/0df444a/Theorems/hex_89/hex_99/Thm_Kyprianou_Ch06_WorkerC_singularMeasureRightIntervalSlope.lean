-- Prove2me | Theorems.hex_89.hex_99.Thm_Kyprianou_Ch06_WorkerC_singularMeasureRightIntervalSlope
-- name    : Kyprianou.Ch06.WorkerC.singularMeasureRightIntervalSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:27:35.825756+00:00
-- url     : https://prove2.me/theorems/89998ec9-aba3-5275-abd0-d476877c976e
-- title:
--   Finite singular measure has zero right-interval density almost everywhere
-- statement:
--   For a finite measure on the real line singular to Lebesgue measure, the ratio of its mass on the right interval of length h to h converges to zero at Lebesgue-almost every point as h tends to zero from above.
-- source:
--   Besicovitch differentiation theorem; Kyprianou Chapter 6 Corollary 6.11

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
set_option autoImplicit false

/-- A finite singular measure has vanishing right-interval density
at Lebesgue-almost every real point. -/

theorem Kyprianou.Ch06.WorkerC.singularMeasureRightIntervalSlope (mu : Measure Real) [IsFiniteMeasure mu]
    (hs : mu ⟂ₘ (volume : Measure Real)) :
    ∀ᵐ x ∂(volume : Measure Real),
      Tendsto (fun h : Real => (mu (Ioc x (x+h))).toReal / h)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  sorry
