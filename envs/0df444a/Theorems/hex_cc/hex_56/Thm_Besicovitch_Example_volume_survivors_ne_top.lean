-- Prove2me | Theorems.hex_cc.hex_56.Thm_Besicovitch_Example_volume_survivors_ne_top
-- name    : Besicovitch.Example.volume_survivors_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:11.515075+00:00
-- url     : https://prove2.me/theorems/cc56ada2-01f4-5aab-9d7b-116b0aa4718f
-- title:
--   Example: volume survivors ne top
-- statement:
--   The survivors have finite measure.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L311-L312
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L311-L312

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

theorem Besicovitch.Example.volume_survivors_ne_top (L : ℝ) (N n : ℕ) : volume (survivors L N n) ≠ ⊤ := by sorry
