-- Prove2me | Theorems.hex_a4.hex_8a.Thm_Besicovitch_diam_pos_of_mem_badConvexSets
-- name    : Besicovitch.diam_pos_of_mem_badConvexSets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:23.234492+00:00
-- url     : https://prove2.me/theorems/a48ad6fa-2cad-5a28-8257-71d3c5e9e219
-- title:
--   Besicovitch: diam pos of mem bad Convex Sets
-- statement:
--   A nonempty open bad convex set has positive diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L57-L65
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L57-L65

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem Besicovitch.diam_pos_of_mem_badConvexSets [Nontrivial E] {mu : Measure E}
    {F V : Set E} {alpha : ℝ} (halpha : 0 < alpha)
    (hV : V ∈ badConvexSets mu F alpha) : 0 < Metric.diam V := by sorry
