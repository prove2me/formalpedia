-- Prove2me | Theorems.hex_85.hex_e3.Thm_Besicovitch_isBounded_of_mem_badConvexSets
-- name    : Besicovitch.isBounded_of_mem_badConvexSets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:39.802264+00:00
-- url     : https://prove2.me/theorems/85e3f971-2687-59c0-b741-5dfff54c9493
-- title:
--   Besicovitch: is Bounded of mem bad Convex Sets
-- statement:
--   A bad convex set with positive leakage coefficient is bounded.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L44-L54
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L44-L54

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

theorem Besicovitch.isBounded_of_mem_badConvexSets {mu : Measure E}
    {F V : Set E} {alpha : ℝ} (halpha : 0 < alpha)
    (hV : V ∈ badConvexSets mu F alpha) : IsBounded V := by sorry
