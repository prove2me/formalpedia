-- Prove2me | Theorems.hex_93.hex_26.Thm_RamanujanNested_oscillatory_bounds
-- name    : RamanujanNested.oscillatory_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:54:04.736655+00:00
-- url     : https://prove2.me/theorems/93263578-82d1-42f7-84dd-f4b11c944423
-- title:
--   Ramanujan Nested: oscillatory bounds
-- statement:
--   Unconditional two-sided bound: `1 - α ≤ a_k ≤ 1 + α`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Oscillatory.lean#L36-L43
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Oscillatory.lean#L36-L43

module
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.oscillatory_bounds {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    1 - α ≤ oscillatoryCoeff α k ∧ oscillatoryCoeff α k ≤ 1 + α := by sorry
