-- Prove2me | Theorems.hex_7d.hex_5b.Thm_Besicovitch_Example_volume_le_hausdorffMeasure_graphMap_image
-- name    : Besicovitch.Example.volume_le_hausdorffMeasure_graphMap_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:42.571388+00:00
-- url     : https://prove2.me/theorems/7d5b5586-80fd-5710-b57e-46148602846e
-- title:
--   Example: volume le hausdorff Measure graph Map image
-- statement:
--   **(B≥)** The Hausdorff measure of a piece of the graph is at least the measure of its base.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L71-L77
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L71-L77

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.volume_le_hausdorffMeasure_graphMap_image (A : Set ℝ) :
    volume A ≤ μH[1] (graphMap '' A) := by sorry
