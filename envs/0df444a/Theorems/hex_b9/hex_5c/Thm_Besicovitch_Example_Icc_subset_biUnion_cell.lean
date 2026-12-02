-- Prove2me | Theorems.hex_b9.hex_5c.Thm_Besicovitch_Example_Icc_subset_biUnion_cell
-- name    : Besicovitch.Example.Icc_subset_biUnion_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:24.662784+00:00
-- url     : https://prove2.me/theorems/b95cb182-ecf8-5cd4-91b2-754765dde2c7
-- title:
--   Example: Icc subset bi Union cell
-- statement:
--   `[0, 1]` is covered by the level-`M` cells with indices `0, …, cellIndex M 1`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L183-L191
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L183-L191

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.Icc_subset_biUnion_cell (M : ℕ) :
    Icc (0 : ℝ) 1 ⊆ ⋃ i ∈ Finset.Icc (0 : ℤ) (cellIndex M 1), cell M i := by sorry
