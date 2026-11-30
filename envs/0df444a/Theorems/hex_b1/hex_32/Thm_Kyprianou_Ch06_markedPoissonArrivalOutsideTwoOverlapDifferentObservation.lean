-- Prove2me | Theorems.hex_b1.hex_32.Thm_Kyprianou_Ch06_markedPoissonArrivalOutsideTwoOverlapDifferentObservation
-- name    : Kyprianou.Ch06.markedPoissonArrivalOutsideTwoOverlapDifferentObservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T08:55:47.892177+00:00
-- url     : https://prove2.me/theorems/b1326e80-cd97-44e7-9e83-b1453e7493b8
-- title:
--   Chapter 6 A-arrival independence for overlapping two-count observations that are not identical
-- statement:
--   Under the original marked-Poisson source hypotheses, prove first A-arrival survival independence from two outside mark-count events with overlapping mark sets and with at least one difference in the mark set or observation time. The identical-event case B0=B1 and times0=times1 has a separately provable source-faithful reduction to the Proved singleton independence lemma. Arbitrary count levels, possible overlap and all original assumptions are retained.

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.markedPoissonArrivalOutsideTwoOverlapDifferentObservation
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E)
    (N : Omega → NNReal → Set E → Nat)
    (A : Set E) (firstMark : Omega → Option E)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (hA : MeasurableSet A)
    (hFinite : n A < ⊤)
    (hMark : ∀ᵐ omega ∂P,
      let sigma : WithTop NNReal :=
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t : NNReal | 0 < t ∧ 0 < N omega t A})
      (sigma = ⊤ → firstMark omega = none) ∧
      (sigma ≠ ⊤ → ∃ x : E,
        firstMark omega = some x ∧ x ∈ A ∧
        0 < N omega (sigma.untopD 0) {x})) :
    let sigma : Omega → WithTop NNReal := fun omega =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ 0 < N omega t A})
    (∀ (times : Fin 2 → NNReal)
      (B : Fin 2 → Set E) (counts : Fin 2 → Nat) (t : NNReal),
      ¬ Disjoint (B 0) (B 1) →
      ¬ (B 0 = B 1 ∧ times 0 = times 1) →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Aᶜ ∧ n (B i) < ⊤) →
        P {omega | (t : WithTop NNReal) < sigma omega ∧
          (∀ i : Fin 2, N omega (times i) (B i) = counts i)} =
          P {omega | (t : WithTop NNReal) < sigma omega} *
            P {omega |
              ∀ i : Fin 2, N omega (times i) (B i) = counts i}) := by sorry
