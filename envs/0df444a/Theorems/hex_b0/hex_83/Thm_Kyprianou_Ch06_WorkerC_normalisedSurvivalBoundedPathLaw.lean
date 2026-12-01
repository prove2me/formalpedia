-- Prove2me | Theorems.hex_b0.hex_83.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalBoundedPathLaw
-- name    : Kyprianou.Ch06.WorkerC.normalisedSurvivalBoundedPathLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:54:34.86787+00:00
-- url     : https://prove2.me/theorems/b083c101-f2a8-57f2-85f5-d19844eb202f
-- title:
--   Normalised survival-conditioned projective law agrees with every bounded-horizon coordinate law
-- statement:
--   The normalised projective law agrees with the original process conditioned on survival to the horizon, jointly at every collection of deterministic times bounded by that horizon, as an equality of measures on the coordinate product.
-- source:
--   Kyprianou (2006), Theorem 6.10; bounded-horizon consistency of killed ladder laws.

import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.ENNReal.Inv
open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.normalisedSurvivalBoundedPathLaw {Omega E T : Type} [m : MeasurableSpace Omega]
    [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (Y : NNReal → Omega → E)
    (S : NNReal → Set Omega)
    (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (hY : ∀ t, @Measurable Omega E (F t) inferInstance (Y t))
    (hPos : ∀ t, P (S t) ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ S t) = P (D ∩ S s) * P (S (t-s)))
    (Q : Measure (NNReal → E)) [IsProbabilityMeasure Q]
    (hFinite : ∀ I : Finset NNReal, Q.map I.restrict =
      (P (S (I.sup id)))⁻¹ •
        (P.restrict (S (I.sup id))).map (fun w (i : I) => Y i w))
    (H : NNReal) (d : T → NNReal) (hd : ∀ i, d i ≤ H) :
    Q.map (fun z i => z (d i)) =
      ((P (S H))⁻¹ • P.restrict (S H)).map (fun w i => Y (d i) w) := by
  sorry
