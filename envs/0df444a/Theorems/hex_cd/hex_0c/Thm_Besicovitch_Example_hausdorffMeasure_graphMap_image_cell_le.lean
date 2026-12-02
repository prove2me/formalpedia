-- Prove2me | Theorems.hex_cd.hex_0c.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_cell_le
-- name    : Besicovitch.Example.hausdorffMeasure_graphMap_image_cell_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:38.629344+00:00
-- url     : https://prove2.me/theorems/cd0c9c37-1495-567a-8d6c-3d180706d509
-- title:
--   Example: hausdorff Measure graph Map image cell le
-- statement:
--   The graph over a level-`n ≥ 1` cell has Hausdorff measure at most twice the cell's length.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L85-L95
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L85-L95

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

theorem Besicovitch.Example.hausdorffMeasure_graphMap_image_cell_le {n : ℕ} (i : ℤ) :
    μH[1] (graphMap '' cell n i) ≤ 2 * volume (cell n i) := by sorry
