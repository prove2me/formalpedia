-- Prove2me | Theorems.hex_d9.hex_b2.Thm_Kyprianou_Ch06_firstArrivalZeroCountAe
-- name    : Kyprianou.Ch06.firstArrivalZeroCountAe
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T12:17:50.41102+00:00
-- url     : https://prove2.me/theorems/d9b2ae5d-4981-58fa-b25f-b055fb27f10d
-- title:
--   First marked Poisson survival agrees almost surely with zero count
-- statement:
--   The first arrival survival event at each deterministic time agrees almost surely with the zero-count event. The existing continuous-zero-count sandwich gives equal probabilities; the almost-sure inclusion and null measurability upgrade this to almost-sure equivalence.
-- source:
--   Kyprianou (2006), Lemma 6.18, supporting clock-survival reduction.

import Mathlib
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.firstArrivalZeroCountAe
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : Kyprianou.Ch06.IsMarkedPoissonPointProcess P n N)
    (A : Set E) (hA : MeasurableSet A) (hFA : n A < ⊤)
    (t : NNReal) :
    ∀ᵐ omega ∂P, ((t : WithTop NNReal) <
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N omega u A})) ↔ N omega t A = 0 := by sorry
