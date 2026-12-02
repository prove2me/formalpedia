-- Prove2me | Theorems.hex_85.hex_dc.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_le
-- name    : Besicovitch.Example.hausdorffMeasure_graphMap_image_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:43.532023+00:00
-- url     : https://prove2.me/theorems/85dcc0da-cdd8-5d86-8ccc-7e386b1d4533
-- title:
--   Example: hausdorff Measure graph Map image le
-- statement:
--   **(B≤)** The graph over any set has Hausdorff measure at most twice its Lebesgue measure.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L122-L139
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L122-L139

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.hausdorffMeasure_graphMap_image_le (A : Set ℝ) :
    μH[1] (graphMap '' A) ≤ 2 * volume A := by sorry
