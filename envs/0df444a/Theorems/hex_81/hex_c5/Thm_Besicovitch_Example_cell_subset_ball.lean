-- Prove2me | Theorems.hex_81.hex_c5.Thm_Besicovitch_Example_cell_subset_ball
-- name    : Besicovitch.Example.cell_subset_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:26.105149+00:00
-- url     : https://prove2.me/theorems/81c56053-1594-5cc4-9a25-daef30d09399
-- title:
--   Example: cell subset ball
-- statement:
--   The cell of `x` lies within `cellLength n` of `x`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L59-L65
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean#L59-L65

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

theorem Besicovitch.Example.cell_subset_ball (n : ℕ) (x : ℝ) :
    cell n (cellIndex n x) ⊆ Metric.ball x (cellLength n) := by sorry
