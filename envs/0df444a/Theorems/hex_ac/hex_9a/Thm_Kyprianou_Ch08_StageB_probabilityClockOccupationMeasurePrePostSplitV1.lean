-- Prove2me | Theorems.hex_ac.hex_9a.Thm_Kyprianou_Ch08_StageB_probabilityClockOccupationMeasurePrePostSplitV1
-- name    : Kyprianou.Ch08.StageB.probabilityClockOccupationMeasurePrePostSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:36:50.116042+00:00
-- url     : https://prove2.me/theorems/ac9a2d45-9af3-50d0-a57e-ed117b54593b
-- title:
--   Occupation measure and its pre-stop and post-stop components
-- statement:
--   For a jointly measurable process observed at an independent probability clock, the unrestricted occupation is the sum of its components strictly before and at or after an extended time. The first component is a subprobability measure with the stated support.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.probabilityClockOccupationMeasurePrePostSplitV1 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (Y : ℝ≥0 → Ω → E) (hY : Measurable (Function.uncurry Y)) (C : Set E)
    (hC : MeasurableSet C)
    (hSupp : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → Y t ω ∈ C) :
    ∃ U : Measure E, U Set.univ ≤ 1 ∧ U Cᶜ = 0 ∧
      ∀ A : Set E, MeasurableSet A →
        U A = (∫⁻ t, P {ω | (t : WithTop ℝ≥0) < τ ω ∧ Y t ω ∈ A} ∂ν) ∧
        (∫⁻ t, P {ω | Y t ω ∈ A} ∂ν) =
          U A + ∫⁻ t, P {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ Y t ω ∈ A} ∂ν := by sorry
