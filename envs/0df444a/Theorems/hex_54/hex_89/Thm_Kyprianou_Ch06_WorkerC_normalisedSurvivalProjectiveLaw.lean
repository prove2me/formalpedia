-- Prove2me | Theorems.hex_54.hex_89.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalProjectiveLaw
-- name    : Kyprianou.Ch06.WorkerC.normalisedSurvivalProjectiveLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:50:15.854672+00:00
-- url     : https://prove2.me/theorems/5489bc3a-6db6-543f-aa00-e8d3c167b341
-- title:
--   Consistent survival-conditioned finite-dimensional laws admit a projective coordinate law
-- statement:
--   For a process adapted to a filtration with strictly positive survival probabilities and the stated regeneration factorisation, conditioning any finite collection of coordinates on survival to its latest time gives a projective probability family. There exists a probability measure on the coordinate product with precisely these marginals.
-- source:
--   Kyprianou (2006), Theorem 6.10; normalisation and Kolmogorov extension of killed ladder finite-dimensional laws.

import Theorems.hex_33.hex_58.Thm_MeasureTheory_isProjectiveLimit_projectiveLimit
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.ENNReal.Inv
import Mathlib.Topology.MetricSpace.Polish
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.normalisedSurvivalProjectiveLaw {Omega E : Type} [m : MeasurableSpace Omega]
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
      ∀ I : Finset NNReal,
      Q.map I.restrict =
        (P (S (I.sup id)))⁻¹ •
          (P.restrict (S (I.sup id))).map (fun w (i : I) => Y i w) := by
  sorry
