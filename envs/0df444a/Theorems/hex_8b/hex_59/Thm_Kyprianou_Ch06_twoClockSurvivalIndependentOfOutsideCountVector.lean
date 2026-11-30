-- Prove2me | Theorems.hex_8b.hex_59.Thm_Kyprianou_Ch06_twoClockSurvivalIndependentOfOutsideCountVector
-- name    : Kyprianou.Ch06.twoClockSurvivalIndependentOfOutsideCountVector
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T12:20:46.922219+00:00
-- url     : https://prove2.me/theorems/8b5944da-1c7f-4dfa-b893-77e9870c6b6d
-- title:
--   Joint competing-clock survival independent of arbitrary outside count cylinder
-- statement:
--   Transfer the proved joint zero-count factorisation for arbitrary outside count cylinders using the almost-sure equivalence of deterministic-time survival and zero count.
-- source:
--   Kyprianou (2006), Lemma 6.18.

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.twoClockSurvivalIndependentOfOutsideCountVector
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N)
    (A B D : Set E) (hA : MeasurableSet A) (hFA : n A < ⊤)
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBD : Disjoint B D) (hFB : n B < ⊤) (hFD : n D < ⊤)
    (hBA : B ⊆ A) (hDA : D ⊆ A)
    (m : Nat) (times : Fin m → NNReal) (C : Fin m → Set E)
    (counts : Fin m → Nat)
    (hC : ∀ i, MeasurableSet (C i) ∧ C i ⊆ Aᶜ ∧ n (C i) < ⊤)
    (s t : NNReal) :
    let f : Omega → WithTop NNReal := fun omega =>
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N omega u B})
    let g : Omega → WithTop NNReal := fun omega =>
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N omega u D})
    let H : Set Omega := {omega | ∀ i, N omega (times i) (C i) = counts i}
    P {omega | (s : WithTop NNReal) < f omega ∧
      (t : WithTop NNReal) < g omega ∧ omega ∈ H} =
    P {omega | (s : WithTop NNReal) < f omega ∧
      (t : WithTop NNReal) < g omega} * P H := by sorry
