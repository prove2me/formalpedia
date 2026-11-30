-- Prove2me | Theorems.hex_8e.hex_29.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalClampedLawExists
-- name    : Kyprianou.Ch06.WorkerC.normalisedSurvivalClampedLawExists
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:41:31.164032+00:00
-- url     : https://prove2.me/theorems/8e2988c6-7db6-5327-928c-bd0b81e57c32
-- title:
--   Existence of the normalised survival-conditioned clamped law
-- statement:
--   Under positive survival and consistent survival-tail factorisation, there exists a probability law whose entire clamped coordinate laws equal the corresponding survival-conditioned original coordinate laws.
-- source:
--   Kyprianou Chapter 6 Worker C: corrected killed ladder law

import Theorems.hex_54.hex_89.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalProjectiveLaw
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.ENNReal.Inv
open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.normalisedSurvivalClampedLawExists {Omega E : Type} [m : MeasurableSpace Omega]
    [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (Y : NNReal → Omega → E)
    (S : NNReal → Set Omega)
    (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (hY : ∀ t, @Measurable Omega E (F t) inferInstance (Y t))
    (hPos : ∀ t, P (S t) ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ S t) = P (D ∩ S s) * P (S (t-s))) :
    ∃ Q : Measure (NNReal → E), IsProbabilityMeasure Q ∧
      ∀ H : NNReal, Q.map (fun z t => z (min t H)) =
        ((P (S H))⁻¹ • P.restrict (S H)).map (fun w t => Y (min t H) w) := by
  sorry
