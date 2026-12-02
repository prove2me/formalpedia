-- Prove2me | Theorems.hex_a9.hex_db.Thm_Besicovitch_restrict_hausdorffMeasure_ball
-- name    : Besicovitch.restrict_hausdorffMeasure_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:23.103912+00:00
-- url     : https://prove2.me/theorems/a9db5b79-8287-51e8-940e-cf8deacb0c0b
-- title:
--   Besicovitch: restrict hausdorff Measure ball
-- statement:
--   Hausdorff measure restricted to a set evaluates balls by intersection with that set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityBasic.lean#L30-L32
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityBasic.lean#L30-L32

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.restrict_hausdorffMeasure_ball (s : Set X) (x : X) (r : ℝ) :
    (μH[1].restrict s) (Metric.ball x r) = μH[1] (s ∩ Metric.ball x r) := by sorry
