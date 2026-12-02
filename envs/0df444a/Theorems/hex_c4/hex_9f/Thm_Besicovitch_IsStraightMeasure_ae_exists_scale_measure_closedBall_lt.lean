-- Prove2me | Theorems.hex_c4.hex_9f.Thm_Besicovitch_IsStraightMeasure_ae_exists_scale_measure_closedBall_lt
-- name    : Besicovitch.IsStraightMeasure.ae_exists_scale_measure_closedBall_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:41.173587+00:00
-- url     : https://prove2.me/theorems/c49fb25e-379f-540a-ada5-61bf0cac04df
-- title:
--   Is Straight Measure: ae exists scale measure closed Ball lt
-- statement:
--   A measure singular to a straight measure has arbitrarily small linear ball bounds
--   at almost every point for the straight measure.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/StraightDifferentiation.lean#L97-L136
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/StraightDifferentiation.lean#L97-L136

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable [SecondCountableTopology X]
variable [BorelSpace X]

theorem Besicovitch.IsStraightMeasure.ae_exists_scale_measure_closedBall_lt
    {mu nu : Measure X} [IsFiniteMeasure nu]
    (hmu : IsStraightMeasure mu) (hsingular : nu ⟂ₘ mu) {k : ℝ} (hk : 0 < k) :
    ∀ᵐ x ∂mu, ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
      nu (Metric.closedBall x r) < ENNReal.ofReal (k * r) := by sorry
