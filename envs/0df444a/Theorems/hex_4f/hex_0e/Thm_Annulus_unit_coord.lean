-- Prove2me | Theorems.hex_4f.hex_0e.Thm_Annulus_unit_coord
-- name    : Annulus.unit_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:51.479999+00:00
-- url     : https://prove2.me/theorems/4f0e810e-3407-5ade-98aa-71bf7a08826a
-- title:
--   Annulus: unit coord
-- statement:
--   The Annulus construction uses the unit coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L23-L24
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L23-L24

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.unit_coord {a : Plane} (ha : ‖a‖ = 1) : a 0 ^ 2 + a 1 ^ 2 = 1 := by sorry
