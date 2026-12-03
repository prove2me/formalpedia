-- Prove2me | Theorems.hex_ba.hex_19.Thm_markedRawContactAndRestartDecoderV8
-- name    : markedRawContactAndRestartDecoderV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:47:02.979011+00:00
-- url     : https://prove2.me/theorems/ba19e9e1-eee3-5e38-864a-7632fe60bc5c
-- title:
--   Measurable chronological contact and restart from the raw path
-- statement:
--   The chronological contact index and the shifted path at that contact admit simultaneous measurable versions that depend only on the process path.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
import Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_27.hex_75.Thm_Kyprianou_Ch06_WorkerC_markedClockFullPathIndependence
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem markedRawContactAndRestartDecoderV8
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (F₀ : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F₀ X L)
    (hComplete₀ : ∀ t A, P A = 0 → @MeasurableSet Omega (F₀ t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    ∃ (H : (NNReal → ℝ) → Nat → WithTop NNReal)
      (G : Nat → (NNReal → ℝ) → (NNReal → ℝ)), Measurable H ∧ (∀ n, Measurable (G n)) ∧
      (∀ᵐ w ∂P, ∀ n, H (fun t => X t w) n =
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})) ∧
      (∀ᵐ w ∂P, ∀ n t, G n (fun t => X t w) t =
        X ((H (fun t => X t w) n).untopD 0+t) w-X ((H (fun t => X t w) n).untopD 0) w) := by sorry
