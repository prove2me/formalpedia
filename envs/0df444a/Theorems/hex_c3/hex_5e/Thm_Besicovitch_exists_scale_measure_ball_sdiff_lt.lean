-- Prove2me | Theorems.hex_c3.hex_5e.Thm_Besicovitch_exists_scale_measure_ball_sdiff_lt
-- name    : Besicovitch.exists_scale_measure_ball_sdiff_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:01.309466+00:00
-- url     : https://prove2.me/theorems/c35e747f-5aa6-506a-ae3e-2f4934f024b7
-- title:
--   Besicovitch: exists scale measure ball sdiff lt
-- statement:
--   At a density point of `F`, straightness makes the mass outside `F` smaller than any prescribed
--   positive linear function of the radius.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/DensityPoint.lean#L79-L122
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/DensityPoint.lean#L79-L122

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem Besicovitch.exists_scale_measure_ball_sdiff_lt
    {mu : Measure X} [IsFiniteMeasure mu]
    (hmu : IsStraightMeasure mu) {F : Set X}
    {z : X}
    (hdensity : Tendsto
      (fun r ↦ mu (Fᶜ ∩ Metric.closedBall z r) / mu (Metric.closedBall z r))
      (𝓝[>] 0) (𝓝 0)) {k : ℝ} (hk : 0 < k) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
      mu (Metric.ball z r \ F) < ENNReal.ofReal (k * r) := by sorry
