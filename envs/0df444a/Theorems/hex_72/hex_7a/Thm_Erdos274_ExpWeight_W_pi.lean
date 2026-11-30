-- Prove2me | Theorems.hex_72.hex_7a.Thm_Erdos274_ExpWeight_W_pi
-- name    : Erdos274.ExpWeight.W_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:55.475139+00:00
-- url     : https://prove2.me/theorems/727ac701-4ae0-582e-acb0-5d4d02fe2ad3
-- title:
--   Exp Weight: W pi
-- statement:
--   **The mass of a product set** is the product of the coordinate masses.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L161-L170
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L161-L170

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}

theorem Erdos274.ExpWeight.W_pi (C : ι → Set ℕ) :
    W r (univ.pi C) = ∏ i, ∑' m, (C i).indicator (r i ^ ·) m := by sorry
