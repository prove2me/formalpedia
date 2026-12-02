-- Prove2me | Theorems.hex_72.hex_77.Thm_Besicovitch_Example_ofReal_half_le_lowerOneDensity_graphMap
-- name    : Besicovitch.Example.ofReal_half_le_lowerOneDensity_graphMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:55.85574+00:00
-- url     : https://prove2.me/theorems/7277409e-fcb5-58aa-b350-bfa84011dc1f
-- title:
--   Example: of Real half le lower One Density graph Map
-- statement:
--   For every `θ < 1`, the lower density of the graph at an interior graph point is at least
--   `θ / 2`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L139-L150
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L139-L150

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

theorem Besicovitch.Example.ofReal_half_le_lowerOneDensity_graphMap {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (θ / 2) ≤ lowerOneDensity besicovitchSet (graphMap x) := by sorry
