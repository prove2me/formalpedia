-- Prove2me | Theorems.hex_c8.hex_ec.Thm_Kyprianou_Ch06_WorkerC_markedContactPathIndependence
-- name    : Kyprianou.Ch06.WorkerC.markedContactPathIndependence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:01:16.541331+00:00
-- url     : https://prove2.me/theorems/c8ec2f86-404d-550d-8976-7cbd401339bf
-- title:
--   Independent exponential marks and measurable chronological contact sequence
-- statement:
--   On a complete probability space the chronological contact time-height sequence admits measurable versions independent of the entire iid exponential mark sequence, with the exact marked-clock representation.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
import Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_27.hex_75.Thm_Kyprianou_Ch06_WorkerC_markedClockFullPathIndependence
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The complete indexed contact time-height sequence is independent of
the independently marked clock's mark sequence, up to measurable versions. -/

theorem Kyprianou.Ch06.WorkerC.markedContactPathIndependence {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (d : Nat → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j) :
    ∃ (rate : Real) (M : Nat → Omega → NNReal)
      (T : Omega → Nat → WithTop NNReal) (Y : Omega → Nat → NNReal × NNReal),
      0 < rate ∧ (∀ i, Measurable (M i)) ∧
      (∀ i t, P {w | t < M i w} = ENNReal.ofReal (Real.exp (-rate * (t : Real)))) ∧
      iIndepFun M P ∧ Measurable T ∧ Measurable Y ∧
      IndepFun (fun w i => M i w) (fun w => (T w,Y w)) P ∧
      (∀ᵐ w ∂P, (∀ n, T w n =
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})) ∧
        (∀ n, Y w n = ((T w n).untopD 0,(X ((T w n).untopD 0) w).toNNReal)) ∧
        ∀ t, ( {r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite ∧
          L t w = ∑ i ∈ Finset.range (({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard+1), M i w) := by
  sorry
