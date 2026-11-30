-- Prove2me | Theorems.hex_a1.hex_32.Thm_Erdos274_ExpWeight_W_union_of_disjoint
-- name    : Erdos274.ExpWeight.W_union_of_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:07:11.201418+00:00
-- url     : https://prove2.me/theorems/a132a3b0-af17-48d1-87a7-4c98afaae8d0
-- title:
--   Exp Weight: W union of disjoint
-- statement:
--   The Exp Weight construction uses the W union of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L97-L100
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L97-L100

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

theorem Erdos274.ExpWeight.W_union_of_disjoint {S T : Set (ι → ℕ)} (h : Disjoint S T) :
    W r (S ∪ T) = W r S + W r T := by sorry
