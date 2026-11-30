-- Prove2me | Theorems.hex_a8.hex_23.Thm_Erdos274_ExpWeight_w_add
-- name    : Erdos274.ExpWeight.w_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:07:16.130602+00:00
-- url     : https://prove2.me/theorems/a82371b5-39ff-40cb-a682-afaaa0be567e
-- title:
--   Exp Weight: w add
-- statement:
--   The Exp Weight construction uses the w add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L65-L66
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L65-L66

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

theorem Erdos274.ExpWeight.w_add (r : ι → ℝ≥0∞) (a b : ι → ℕ) : w r (a + b) = w r a * w r b := by sorry
