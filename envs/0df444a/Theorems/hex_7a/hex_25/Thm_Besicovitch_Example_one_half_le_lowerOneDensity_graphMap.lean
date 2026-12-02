-- Prove2me | Theorems.hex_7a.hex_25.Thm_Besicovitch_Example_one_half_le_lowerOneDensity_graphMap
-- name    : Besicovitch.Example.one_half_le_lowerOneDensity_graphMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:05.28436+00:00
-- url     : https://prove2.me/theorems/7a25d977-d9c2-57f5-b252-a75e10c5008f
-- title:
--   Example: one half le lower One Density graph Map
-- statement:
--   **The lower density of Besicovitch's set is at least `1/2`** at every interior point of the
--   graph.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L154-L165
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L154-L165

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.one_half_le_lowerOneDensity_graphMap {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 / 2) ≤ lowerOneDensity besicovitchSet (graphMap x) := by sorry
