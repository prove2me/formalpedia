-- Prove2me | Theorems.hex_b7.hex_98.Thm_Kyprianou_Ch06_Bridges_rescaleIndependentExponentialClockV2
-- name    : Kyprianou.Ch06.Bridges.rescaleIndependentExponentialClockV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:51:18.736177+00:00
-- url     : https://prove2.me/theorems/b7985cf0-4c57-4966-a003-1dafbae59470
-- title:
--   Independent exponential clock of an arbitrary positive rate
-- statement:
--   Scale the given rate-p exponential observation clock by p/q. The strict survival identity changes to rate q and cylinder independence survives taking the measurable preimage under this scaling.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.rescaleIndependentExponentialClockV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e : Omega → NNReal) (he : Measurable e)
    (p q : Real) (hp : 0 < p) (hq : 0 < q)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∃ E : Omega → NNReal, Measurable E ∧
      (∀ t : NNReal, P {w | t < E w} =
        ENNReal.ofReal (Real.exp (-q*(t : Real)))) ∧
      (∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {w | E w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
          P {w | E w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) := by
  sorry
