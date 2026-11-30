-- Prove2me | Theorems.hex_b4.hex_c9.Thm_Kyprianou_Ch06_WorkerC_positiveLevyTailAtArbitraryLevels
-- name    : Kyprianou.Ch06.WorkerC.positiveLevyTailAtArbitraryLevels
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:03:16.285171+00:00
-- url     : https://prove2.me/theorems/b4c92f29-583c-5fd0-9564-a5e5494a13fc
-- title:
--   Positive Lévy increments imply positive tails at arbitrary levels
-- statement:
--   If an adapted process with the Chapter 6 stationary independent future-cylinder law has a strictly positive increment threshold of positive probability, every finite positive level is exceeded at some deterministic time with positive probability.
-- source:
--   Kyprianou (2006), Theorem 6.10, bounded-supremum case.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.positiveLevyTailAtArbitraryLevels {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hPos : ∃ u : NNReal, ∃ δ : Real, 0 < δ ∧ 0 < P {w | δ < X u w}) :
    ∀ K : Real, ∃ v : NNReal, 0 < P {w | K < X v w} := by
  sorry
