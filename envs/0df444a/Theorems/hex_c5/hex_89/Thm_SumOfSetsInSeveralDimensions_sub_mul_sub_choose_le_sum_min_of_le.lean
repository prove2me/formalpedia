-- Prove2me | Theorems.hex_c5.hex_89.Thm_SumOfSetsInSeveralDimensions_sub_mul_sub_choose_le_sum_min_of_le
-- name    : SumOfSetsInSeveralDimensions.sub_mul_sub_choose_le_sum_min_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T04:08:32.40806+00:00
-- url     : https://prove2.me/theorems/c589da18-4998-40bc-949d-16773f92cd31
-- title:
--   Sum Of Sets In Several Dimensions: sub mul sub choose le sum min of le
-- statement:
--   The Sum Of Sets In Several Dimensions construction uses the sub mul sub choose le sum min of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/SumOfSetsInSeveralDimensions/blob/1f8da867debcce675e07cac515ea9598c1245a92/SumOfSetsInSeveralDimensions/FreimanDimensionSumsetBounds.lean#L217-L221
-- source:
--   https://github.com/gdahia/SumOfSetsInSeveralDimensions/blob/1f8da867debcce675e07cac515ea9598c1245a92/SumOfSetsInSeveralDimensions/FreimanDimensionSumsetBounds.lean#L217-L221

module
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Definitions.hex_05.hex_24.Def_SumOfSetsInSeveralDimensions_FreimanDimension
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Definitions.hex_40.hex_31.Def_SumOfSetsInSeveralDimensions_AffineDimSumset
public import Definitions.hex_11.hex_d2.Def_SumOfSetsInSeveralDimensions_LowerBound
public import Definitions.hex_ac.hex_1c.Def_SumOfSetsInSeveralDimensions_FreimanDimensionSumsetBounds
set_option autoImplicit true
@[expose] public section
public section
open SumOfSetsInSeveralDimensions
open Finset
open scoped Pointwise
noncomputable section

theorem SumOfSetsInSeveralDimensions.sub_mul_sub_choose_le_sum_min_of_le {a b r d : ℕ} (hba : b ≤ a) (hrd : r ≤ d + 1) :
    (r - 1) * b - (r + 1).choose 2 ≤ ∑ t ∈ Icc 1 (b - 1), min d (a - t) := by sorry
