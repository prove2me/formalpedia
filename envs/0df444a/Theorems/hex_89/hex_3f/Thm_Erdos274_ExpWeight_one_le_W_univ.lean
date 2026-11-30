-- Prove2me | Theorems.hex_89.hex_3f.Thm_Erdos274_ExpWeight_one_le_W_univ
-- name    : Erdos274.ExpWeight.one_le_W_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:09.763004+00:00
-- url     : https://prove2.me/theorems/893f04c8-dadf-4fdb-823d-56b332d5c9af
-- title:
--   Exp Weight: one le W univ
-- statement:
--   The Exp Weight construction uses the one le W univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L231-L234
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L231-L234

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
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}

theorem Erdos274.ExpWeight.one_le_W_univ : 1 ≤ W r univ := by sorry
