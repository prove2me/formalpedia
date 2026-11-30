-- Prove2me | Theorems.hex_8b.hex_ed.Thm_Erdos274_ExpWeight_W_finset
-- name    : Erdos274.ExpWeight.W_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:13:41.586497+00:00
-- url     : https://prove2.me/theorems/8bed010b-a116-585a-8ec1-9b83496f11d1
-- title:
--   Exp Weight: W finset
-- statement:
--   The Exp Weight construction uses the W finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L110-L111
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L110-L111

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

theorem Erdos274.ExpWeight.W_finset (s : Finset (ι → ℕ)) : W r (s : Set (ι → ℕ)) = ∑ z ∈ s, w r z := by sorry
