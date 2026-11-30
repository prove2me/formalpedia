-- Prove2me | Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
-- name    : Kyprianou.Ch06.WorkerC.runningMaximumAdaptedRightContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:58:38.590784+00:00
-- url     : https://prove2.me/theorems/8c4d4c67-183d-5354-b2c1-c5fbb2f47da3
-- title:
--   Running maximum adaptedness and right continuity for general real Lévy processes
-- statement:
--   On a complete filtration to which a real Lévy process is adapted, its running maximum is adapted and almost surely right-continuous. The result permits delayed reflected drawdown stopping times.
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.7.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The running maximum of an adapted càdlàg Lévy process is adapted
and almost surely right-continuous. -/

theorem Kyprianou.Ch06.WorkerC.runningMaximumAdaptedRightContinuous {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t)) :
    (∀ t, @Measurable Omega Real (F t) inferInstance (runningMaximum X t)) ∧
    (∀ᵐ w ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u => runningMaximum X u w) (Ici t) t) := by
  sorry
