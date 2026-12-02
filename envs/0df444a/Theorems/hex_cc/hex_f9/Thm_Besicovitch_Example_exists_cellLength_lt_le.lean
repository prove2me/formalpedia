-- Prove2me | Theorems.hex_cc.hex_f9.Thm_Besicovitch_Example_exists_cellLength_lt_le
-- name    : Besicovitch.Example.exists_cellLength_lt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:51.018754+00:00
-- url     : https://prove2.me/theorems/ccf99865-127a-5241-9c6a-e43865c9d1b6
-- title:
--   Example: exists cell Length lt le
-- statement:
--   Below any positive radius `r ≤ cellLength n₀` there is a level `n ≥ n₀` with
--   `cellLength (n + 1) < r ≤ cellLength n`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L34-L46
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/LowerDensity.lean#L34-L46

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c8.hex_9e.Def_Besicovitch_Example_LowerDensity
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.exists_cellLength_lt_le {r : ℝ} (hr : 0 < r) {n₀ : ℕ}
    (hr₀ : r ≤ cellLength n₀) :
    ∃ n, n₀ ≤ n ∧ cellLength (n + 1) < r ∧ r ≤ cellLength n := by sorry
