-- Prove2me | Theorems.hex_56.hex_eb.Thm_Kyprianou_Ch06_WorkerA_bertFinitePositiveIntensityNormalisation
-- name    : Kyprianou.Ch06.WorkerA.bertFinitePositiveIntensityNormalisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:46:15.52206+00:00
-- url     : https://prove2.me/theorems/56eba55c-a9f7-5771-82cf-068193df0015
-- title:
--   Finite positive-mark intensity normalisation including rate zero
-- statement:
--   Every finite intensity concentrated on strictly positive marks is a finite nonnegative scalar times a probability law on strictly positive marks, even when the intensity is zero.
-- source:
--   Maller (2018), normalisation of finite positive and negative jump restrictions.

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertFinitePositiveIntensityNormalisation (mu : Measure Real) [IsFiniteMeasure mu]
    (hp : ∀ᵐ x ∂mu, 0 < x) :
    ∃ (r : NNReal) (F : Measure Real), IsProbabilityMeasure F ∧
      (∀ᵐ x ∂F, 0 < x) ∧ (r : ENNReal) = mu univ ∧ mu = (r : ENNReal) • F := by
  sorry
