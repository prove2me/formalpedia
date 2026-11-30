-- Prove2me | Theorems.hex_a2.hex_50.Thm_Erdos274_ExpWeight_add_mem_shift
-- name    : Erdos274.ExpWeight.add_mem_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:06:59.06741+00:00
-- url     : https://prove2.me/theorems/a2503e2f-75ad-4fb0-8363-30a74e77e9a7
-- title:
--   Exp Weight: add mem shift
-- statement:
--   The Exp Weight construction uses the add mem shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L80-L82
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L80-L82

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
omit [Fintype ι]

theorem Erdos274.ExpWeight.add_mem_shift {e : ι → ℕ} {S : Set (ι → ℕ)} {y : ι → ℕ} (hy : y ∈ S) :
    y + e ∈ shift e S := by sorry
