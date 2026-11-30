-- Prove2me | Theorems.hex_ce.hex_05.Thm_Erdos274_ExpWeight_sum_add_weight_le_W_of_injOn
-- name    : Erdos274.ExpWeight.sum_add_weight_le_W_of_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:17.151714+00:00
-- url     : https://prove2.me/theorems/ce05e0b0-3d9e-55ba-a320-d08b59fd93bf
-- title:
--   Exp Weight: sum add weight le W of inj On
-- statement:
--   The weights of distinct points in a finite family, together with one new
--   point, are bounded by the weight of any set containing them.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L197-L217
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L197-L217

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

theorem Erdos274.ExpWeight.sum_add_weight_le_W_of_injOn {κ : Type*}
    (J : Finset κ) (f : κ → ι → ℕ) (hinj : Set.InjOn f J)
    (x : ι → ℕ) (S : Set (ι → ℕ)) (hx : x ∈ S)
    (hxnot : ∀ j ∈ J, x ≠ f j) (hS : ∀ j ∈ J, f j ∈ S) :
    (∑ j ∈ J, w r (f j)) + w r x ≤ W r S := by sorry
