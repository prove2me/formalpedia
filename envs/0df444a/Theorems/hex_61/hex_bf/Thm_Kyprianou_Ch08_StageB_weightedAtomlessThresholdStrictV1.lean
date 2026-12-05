-- Prove2me | Theorems.hex_61.hex_bf.Thm_Kyprianou_Ch08_StageB_weightedAtomlessThresholdStrictV1
-- name    : Kyprianou.Ch08.StageB.weightedAtomlessThresholdStrictV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:57.727644+00:00
-- url     : https://prove2.me/theorems/61bfe9cc-a47b-5983-8e23-7fa53376b713
-- title:
--   Strict and weak threshold events have the same atomless time integral
-- statement:
--   For a measurable extended clock, integrating the weighted probability that the clock is below a time against any atomless time measure gives the same value with strict or weak inequality.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.weightedAtomlessThresholdStrictV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (ν : Measure ℝ≥0) [SFinite ν] [NullSingletonClass ν]
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t * P {ω | τ ω < (t : WithTop ℝ≥0)} ∂ν) =
      ∫⁻ t, f t * P {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∂ν := by sorry
