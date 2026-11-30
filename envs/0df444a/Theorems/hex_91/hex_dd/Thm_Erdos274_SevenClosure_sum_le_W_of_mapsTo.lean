-- Prove2me | Theorems.hex_91.hex_dd.Thm_Erdos274_SevenClosure_sum_le_W_of_mapsTo
-- name    : Erdos274.SevenClosure.sum_le_W_of_mapsTo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:11.125093+00:00
-- url     : https://prove2.me/theorems/91ddf1d9-59c4-56df-8bb3-fbc73911eac3
-- title:
--   Seven Closure: sum le W of maps To
-- statement:
--   The Seven Closure construction uses the sum le W of maps To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L251-L253
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L251-L253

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
open Erdos274.SevenClosure
open Set ExpWeight
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}

theorem Erdos274.SevenClosure.sum_le_W_of_mapsTo (J : Finset κ) (g : κ → ι → ℕ)
    (hinj : Set.InjOn g J) {S : Set (ι → ℕ)} (hS : ∀ p ∈ J, g p ∈ S) :
    ∑ p ∈ J, w r (g p) ≤ W r S := by sorry
