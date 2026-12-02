-- Prove2me | Theorems.hex_b2.hex_b9.Thm_Besicovitch_isSeparable_of_hausdorffMeasure_lt_top
-- name    : Besicovitch.isSeparable_of_hausdorffMeasure_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:55.682574+00:00
-- url     : https://prove2.me/theorems/b2b95957-5f98-57c4-8f2c-16e4d65da7a5
-- title:
--   Besicovitch: is Separable of hausdorff Measure lt top
-- statement:
--   Finite Hausdorff one-measure implies separability, without completeness.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/HausdorffSeparable.lean#L45-L71
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/HausdorffSeparable.lean#L45-L71

module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_79.hex_1e.Def_Besicovitch_Measure_HausdorffSeparable
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.isSeparable_of_hausdorffMeasure_lt_top {s : Set X} (hs : μH[1] s < ∞) :
    IsSeparable s := by sorry
