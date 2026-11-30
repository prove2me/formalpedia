-- Prove2me | Theorems.hex_c4.hex_16.Thm_Kyprianou_Ch06_WorkerC_rawObservationApproximationOfPositiveContactTail
-- name    : Kyprianou.Ch06.WorkerC.rawObservationApproximationOfPositiveContactTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:34:03.521919+00:00
-- url     : https://prove2.me/theorems/c4160249-857b-5568-bd16-58e2c2317e42
-- title:
--   Positive contact tails give raw filtration stopping approximations
-- statement:
--   If strict cuts of a target time admit adapted event versions and the occupation of maximum contacts in every open interval immediately after the target is positive, the target admits decreasing genuine contact stopping approximations in the original filtration. An additional adapted event is observable at each approximating stop.
-- source:
--   Auxiliary result for local time regeneration in Kyprianou (2006), Chapter 6

import Theorems.hex_c5.hex_9d.Thm_Kyprianou_Ch06_WorkerC_rawFiltrationContactObservationGrid
import Theorems.hex_41.hex_9c.Thm_Kyprianou_Ch06_WorkerC_countableContactStopApproximation
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Positive contact occupation immediately after a target time supplies
decreasing genuine raw-filtration contact stops, provided the strict
past-cut events have adapted versions. -/

theorem Kyprianou.Ch06.WorkerC.rawObservationApproximationOfPositiveContactTail {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (mu : Measure NNReal) [SFinite mu] [NullSingletonClass mu]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (T : Omega → WithTop NNReal)
    (K A : NNReal → Set Omega)
    (hK : ∀ t, @MeasurableSet Omega (F t) (K t))
    (hA : ∀ t, @MeasurableSet Omega (F t) (A t))
    (hKE : ∀ t, ∀ᵐ w ∂P, w ∈ K t ↔ T w < (t : WithTop NNReal))
    (hPos : ∀ᵐ w ∂P, ∀ a : NNReal, T w < (a : WithTop NNReal) →
      0 < mu (MaximumContactTimes X w ∩ Ioo ((T w).untopD 0) a)) :
    ∃ R : Nat → Omega → WithTop NNReal,
      (∀ n, IsStopTime F (R n)) ∧
      (∀ w, Antitone (fun n => R n w)) ∧
      (∀ n, P {w | R n w ≠ ⊤ ∧ X ((R n w).untopD 0) w ≠
        runningMaximum X ((R n w).untopD 0) w} = 0) ∧
      (∀ n, @MeasurableSet Omega (InformationAtStop F (R n))
        {w | R n w ≠ ⊤ ∧ w ∈ A ((R n w).untopD 0)}) ∧
      ∀ᵐ w ∂P, (∀ n, R n w ≠ ⊤ → T w < R n w) ∧
        (∀ n, T w ≤ R n w) ∧ Tendsto (fun n => R n w) atTop (nhds (T w)) := by
  sorry
