-- Prove2me | Theorems.hex_a5.hex_f1.Thm_Kyprianou_Ch06_WorkerC_jointSurvivalRectangle
-- name    : Kyprianou.Ch06.WorkerC.jointSurvivalRectangle
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:30:42.1649+00:00
-- url     : https://prove2.me/theorems/a5f1127e-6160-58a7-bc76-14ca319558a1
-- title:
--   Joint survival rectangle law
-- statement:
--   On a measurable lifetime region contained in strict survival of a fixed horizon, every event in the surviving past factors into its normalised horizon probability times the lifetime probability.
-- source:
--   Kyprianou Chapter 6 Worker C: killed ladder representation

import Theorems.hex_98.hex_c9.Thm_Kyprianou_Ch06_WorkerC_survivalLifetimeRestrictedFactorisation
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The past coordinate law and lifetime factor on every lifetime region
contained in strict survival of the horizon. -/

theorem Kyprianou.Ch06.WorkerC.jointSurvivalRectangle {Omega E : Type} [m : MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hFm : ∀ t, F t ≤ m)
    (T : Omega → NNReal) (hT : Measurable T)
    (hPos : ∀ t : NNReal, P {w | t < T w} ≠ 0)
    (hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D →
      P (D ∩ {w | t < T w}) = P (D ∩ {w | s < T w}) * P {w | t-s < T w})
    (H : NNReal) (Y : Omega → E) (hY : @Measurable Omega E (F H) inferInstance Y)
    (Q : Measure E)
    (hLaw : Q = ((P {w | H < T w})⁻¹ • P.restrict {w | H < T w}).map Y)
    (C : Set E) (hC : MeasurableSet C) (B : Set NNReal) (hB : MeasurableSet B)
    (hBH : B ⊆ Ioi H) :
    P {w | Y w ∈ C ∧ T w ∈ B} = Q C * (P.map T) B := by
  sorry
