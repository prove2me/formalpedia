-- Prove2me | Theorems.hex_59.hex_00.Thm_Kyprianou_Ch06_independentExponentialClockCoordinateLaw
-- name    : Kyprianou.Ch06.independentExponentialClockCoordinateLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:27:52.589066+00:00
-- url     : https://prove2.me/theorems/59009a0b-eb66-5dd3-bafb-6ac18a5fb9a8
-- title:
--   Joint coordinate-path law of an independent exponential clock
-- statement:
--   For a coordinate-measurable real path process and independent clock specified by its survival function and finite cylinder factorisation, their joint distribution is the corresponding independent product-clock distribution.
-- source:
--   Kyprianou (2006), Chapter 6 Exercise 6.7; Chapter 4 independent exponential clock path law.

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open scoped NNReal ENNReal
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace Kyprianou.Ch06
theorem independentExponentialClockCoordinateLaw
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (q : ℝ) (hq : 0 < q)
    (e : Ω → NNReal) (he : Measurable e)
    (hlaw : ∀ t : NNReal, (P {ω | t < e ω}).toReal =
      Real.exp (-q * (t : ℝ)))
    (hi : ∀ (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    P.map (fun ω => (e ω, fun t : NNReal => X t ω)) =
      (P.prod (expMeasure q)).map
        (fun z => (z.2.toNNReal, fun t : NNReal => X t z.1)) := by
  sorry
end Kyprianou.Ch06
