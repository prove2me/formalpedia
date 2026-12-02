-- Prove2me | Theorems.hex_b3.hex_22.Thm_Besicovitch_Example_volume_survivors_succ_le
-- name    : Besicovitch.Example.volume_survivors_succ_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:13.205359+00:00
-- url     : https://prove2.me/theorems/b322a59e-7651-553f-9771-fcabaa19ea1a
-- title:
--   Example: volume survivors succ le
-- statement:
--   The recursive estimate for the measure of the survivors.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L327-L337
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L327-L337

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

theorem Besicovitch.Example.volume_survivors_succ_le {L : ℝ} (hL : 0 ≤ L) (N n : ℕ) :
    (volume (survivors L N (n + 1))).toReal ≤
      (1 - 1 / (((N : ℝ) + n + 1) * (L + 1))) * (volume (survivors L N n)).toReal +
        4 * (1 / 2) ^ (n + 1) := by sorry
