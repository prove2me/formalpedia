-- Prove2me | Theorems.hex_b8.hex_b0.Thm_Besicovitch_Example_volume_eq_zero_of_lipschitzOnWith
-- name    : Besicovitch.Example.volume_eq_zero_of_lipschitzOnWith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:16:09.353193+00:00
-- url     : https://prove2.me/theorems/b8b0a8b6-5d19-503e-902f-171c4d2dadb7
-- title:
--   Example: volume eq zero of lipschitz On With
-- statement:
--   **Lipschitz pieces are null.** A subset of `[0, 1]` on which Besicovitch's function is
--   Lipschitz has Lebesgue measure zero.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L405-L423
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L405-L423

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

theorem Besicovitch.Example.volume_eq_zero_of_lipschitzOnWith {L : ℝ≥0} {A : Set ℝ} (hA : A ⊆ Icc 0 1)
    (hg : LipschitzOnWith L besicovitchFun A) : volume A = 0 := by sorry
