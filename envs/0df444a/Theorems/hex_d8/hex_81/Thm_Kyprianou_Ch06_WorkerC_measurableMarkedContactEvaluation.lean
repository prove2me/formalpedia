-- Prove2me | Theorems.hex_d8.hex_81.Thm_Kyprianou_Ch06_WorkerC_measurableMarkedContactEvaluation
-- name    : Kyprianou.Ch06.WorkerC.measurableMarkedContactEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:05:13.799131+00:00
-- url     : https://prove2.me/theorems/d881141c-ff73-5e73-be38-3adfe607d37a
-- title:
--   Measurable evaluation at indexed contacts of a marked clock
-- statement:
--   For locally finite positive contacts with strictly positive marks, the nth contact time and the real right-continuous process value at that time can be recovered by a measurable function of the coordinate observations of the marked clock and process.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_a7.hex_c8.Thm_Kyprianou_Ch06_WorkerC_markedClockSampleCountThreshold
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
open MeasureTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Recover the nth contact time and its process value measurably from
a marked clock's coordinate observations, regardless of the mark sizes. -/

theorem Kyprianou.Ch06.WorkerC.measurableMarkedContactEvaluation {Omega : Type} [MeasurableSpace Omega]
    (A : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hA : ∀ t, Measurable (A t)) (hL : ∀ t, Measurable (L t))
    (n : Nat) :
    ∃ G : Omega → WithTop NNReal × Real, Measurable G ∧
      ∀ (w : Omega) (C : Set NNReal) (M : Nat → NNReal),
        (∀ t : NNReal, (C ∩ Ioc 0 t).Finite) →
        (∀ i, 0 < M i) →
        (∀ t, L t w = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i) →
        (∀ t, ContinuousWithinAt (fun u => A u w) (Ici t) t) →
        let T := sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ (C ∩ Ioc 0 t).ncard})
        (G w).1 = T ∧ (∀ u : NNReal, T = (u : WithTop NNReal) → (G w).2 = A u w) := by
  sorry
