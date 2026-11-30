-- Prove2me | Theorems.hex_6f.hex_91.Thm_Kyprianou_Ch06_WorkerC2_positiveRawContactLowerEnvelope
-- name    : Kyprianou.Ch06.WorkerC2.positiveRawContactLowerEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:22:30.308682+00:00
-- url     : https://prove2.me/theorems/6f9111ed-5772-53a6-aa63-2da57214a919
-- title:
--   Positive measurable raw-path lower envelope for the first strictly positive maximum contact
-- statement:
--   For a real Lévy process irregular for the nonnegative half-line on a complete probability space, there is a measurable raw path functional which is almost surely strictly positive and is a lower bound for every strictly positive maximum contact of any right-continuous path bounded above on compact intervals.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii), non-explosion of maximum contacts.

import Theorems.hex_75.hex_35.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactOnCompleteSpace
import Theorems.hex_d3.hex_42.Thm_Kyprianou_Ch06_WorkerC1_strictContactInfimumFromWeakRationalInfima
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.positiveRawContactLowerEnvelope {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIr : IsIrregularFor P X 0 (Ici 0)) :
    ∃ H : (NNReal → Real) → WithTop NNReal,
      Measurable H ∧ P {w | H (fun t => X t w) = 0} = 0 ∧
      ∀ (z : NNReal → Real),
        (∀ t, ContinuousWithinAt z (Ici t) t) →
        (∀ t, BddAbove (z '' Icc 0 t)) →
        ∀ r : NNReal, 0 < r → z r = sSup (z '' Icc 0 r) →
          H z ≤ (r : WithTop NNReal) := by
  sorry
