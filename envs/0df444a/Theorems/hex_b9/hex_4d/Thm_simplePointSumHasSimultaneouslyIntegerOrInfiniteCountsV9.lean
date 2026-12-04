-- Prove2me | Theorems.hex_b9.hex_4d.Thm_simplePointSumHasSimultaneouslyIntegerOrInfiniteCountsV9
-- name    : simplePointSumHasSimultaneouslyIntegerOrInfiniteCountsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T12:05:12.646311+00:00
-- url     : https://prove2.me/theorems/b94db1de-903c-594e-9495-3bf57658c83b
-- title:
--   Simple atomic measures have integer or infinite counts
-- statement:
--   A countable sum of point masses gives natural counts or infinity on every measurable set.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem simplePointSumHasSimultaneouslyIntegerOrInfiniteCountsV9
    {E : Type} [MeasurableSpace E] (N : Measure E) (A : Set E) (hA : A.Countable)
    (hEq : N = Measure.sum (fun a : A => Measure.dirac a.val)) :
    ∀ B : Set E, MeasurableSet B → (∃ k : Nat, N B = ↑k) ∨ N B = ⊤ := by sorry
