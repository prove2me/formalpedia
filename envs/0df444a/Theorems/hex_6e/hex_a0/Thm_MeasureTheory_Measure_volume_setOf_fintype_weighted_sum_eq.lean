-- Prove2me | Theorems.hex_6e.hex_a0.Thm_MeasureTheory_Measure_volume_setOf_fintype_weighted_sum_eq
-- name    : MeasureTheory.Measure.volume_setOf_fintype_weighted_sum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:05.139839+00:00
-- url     : https://prove2.me/theorems/6ea0ac0f-5f01-4f1e-9e22-83c9988b8cf2
-- title:
--   Measure: volume set Of fintype weighted sum eq
-- statement:
--   A level set of a weighted coordinate sum in a finite real product has volume zero if one
--   of its coefficients is nonzero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L139-L143
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L139-L143

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure

theorem MeasureTheory.Measure.volume_setOf_fintype_weighted_sum_eq {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (i : ι) (hi : a i ≠ 0) (c : ℝ) :
    volume {x : ι → ℝ | ∑ j, a j * x j = c} = 0 := by sorry
