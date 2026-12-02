-- Prove2me | Theorems.hex_c9.hex_6b.Thm_Besicovitch_Example_pairwiseDisjoint_hole
-- name    : Besicovitch.Example.pairwiseDisjoint_hole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:21.915786+00:00
-- url     : https://prove2.me/theorems/c96b6a5b-95e1-5f2e-b638-0fdaa424cc9e
-- title:
--   Example: pairwise Disjoint hole
-- statement:
--   Distinct holes of the same level are disjoint.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L73-L88
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L73-L88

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

theorem Besicovitch.Example.pairwiseDisjoint_hole {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m) (I : Finset ℤ) :
    (I : Set ℤ).PairwiseDisjoint (hole L m) := by sorry
