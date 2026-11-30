-- Prove2me | Theorems.hex_a5.hex_40.Thm_MeasureTheory_Measure_volume_setOf_fintype_sum_eq
-- name    : MeasureTheory.Measure.volume_setOf_fintype_sum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:14.333795+00:00
-- url     : https://prove2.me/theorems/a5404554-a445-4b3a-8457-c9e32980e107
-- title:
--   Measure: volume set Of fintype sum eq
-- statement:
--   A level set of the coordinate sum in a nonempty finite real product has volume zero.
--   The nonempty hypothesis is necessary: in dimension zero the level set at zero is the whole
--   space.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L154-L160
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/FiniteDimensionalHyperplane.lean#L154-L160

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

theorem MeasureTheory.Measure.volume_setOf_fintype_sum_eq {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    volume {x : ι → ℝ | ∑ i, x i = c} = 0 := by sorry
