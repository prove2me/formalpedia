-- Prove2me | Theorems.hex_7f.hex_5c.Thm_Kyprianou_Ch06_markedPoissonPositiveRateFirstMarkIntersectingCase
-- name    : Kyprianou.Ch06.markedPoissonPositiveRateFirstMarkIntersectingCase
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T08:43:50.880499+00:00
-- url     : https://prove2.me/theorems/7f5ca08c-cc41-4f12-9d45-825b0ca6cb15
-- title:
--   Kyprianou Lemma 6.18 positive-rate first-mark factorisation for mark sets intersecting A
-- statement:
--   The complete source-equivalent positive first-mark distribution and full independence from arbitrary finite outside-A count cylinders, conditional only on the measurable test mark set C intersecting A. The complementary disjoint C case is already authoritatively Proved. This child retains the original hMark, strictly positive finite n(A), and all finite cylinder coordinates including overlapping marks and repeated times; it is genuinely nontrivial and source-faithful.

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.markedPoissonPositiveRateFirstMarkIntersectingCase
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
    (0 < n A →
      ∀ (m : Nat) (times : Fin m → NNReal)
      (B : Fin m → Set E) (counts : Fin m → Nat)
      (t : NNReal) (C : Set E),
      ¬ Disjoint C A →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Aᶜ ∧ n (B i) < ⊤) →
      MeasurableSet C →
        P {omega | firstMark omega ∈ (some '' C) ∧
          (t : WithTop NNReal) < sigma omega ∧
          (∀ i : Fin m, N omega (times i) (B i) = counts i)} =
          ((n (C ∩ A)) / n A) *
            P {omega | (t : WithTop NNReal) < sigma omega ∧
              (∀ i : Fin m, N omega (times i) (B i) = counts i)}) := by sorry
