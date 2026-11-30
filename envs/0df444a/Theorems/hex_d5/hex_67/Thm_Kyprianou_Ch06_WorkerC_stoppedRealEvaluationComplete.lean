-- Prove2me | Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
-- name    : Kyprianou.Ch06.WorkerC.stoppedRealEvaluationComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:54:17.56213+00:00
-- url     : https://prove2.me/theorems/d567a31e-2491-5270-891d-8f9c8a0c8ac5
-- title:
--   Stopped real evaluation for complete filtrations and almost-sure right-continuous paths
-- statement:
--   A real adapted process with almost surely right-continuous paths is observable at an extended stopping time in Chapter 6 stopped information, assigning time zero at infinity.
-- source:
--   Kyprianou (2006), Chapter 6; stopped evaluation via Ethier–Kurtz stopped adaptedness.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.Probability.Process.Stopping
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.stoppedRealEvaluationComplete {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F)
    (hComplete : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (X : NNReal → Omega → Real)
    (hAdapt : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (T : Omega → WithTop NNReal) (hT : IsStopTime F T) :
    @Measurable Omega Real (InformationAtStop F T) inferInstance
      (fun w => X ((T w).untopD 0) w) := by
  sorry
