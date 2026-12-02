-- Prove2me | Theorems.hex_84.hex_79.Thm_Besicovitch_Example_iUnion_cellHull_of_isOpen
-- name    : Besicovitch.Example.iUnion_cellHull_of_isOpen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:29.459841+00:00
-- url     : https://prove2.me/theorems/84795ffc-4e4e-506e-ba36-ea2388cc86d7
-- title:
--   Example: i Union cell Hull of is Open
-- statement:
--   The Example construction uses the i Union cell Hull of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L67-L75
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L67-L75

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

theorem Besicovitch.Example.iUnion_cellHull_of_isOpen {U : Set ℝ} (hU : IsOpen U) : ⋃ n, cellHull n U = U := by sorry
