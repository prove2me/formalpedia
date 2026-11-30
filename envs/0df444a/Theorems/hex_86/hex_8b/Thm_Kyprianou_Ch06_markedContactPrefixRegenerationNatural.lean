-- Prove2me | Theorems.hex_86.hex_8b.Thm_Kyprianou_Ch06_markedContactPrefixRegenerationNatural
-- name    : Kyprianou.Ch06.markedContactPrefixRegenerationNatural
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:00:29.566053+00:00
-- url     : https://prove2.me/theorems/868b9912-7117-5685-a0aa-248af2c1f834
-- title:
--   Marked chronological contact-prefix regeneration on a complete space
-- statement:
--   The indexed contact sequence of an admissible independently marked maximum clock has the killed contact-prefix regeneration law on a complete probability space, without completeness or compatibility requirements on the original clock filtration.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_57.hex_3f.Thm_Kyprianou_Ch03_snlCommonVersionFiltrationFieldsV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
import Theorems.hex_20.hex_c5.Thm_Kyprianou_Ch06_WorkerC_indexedContactRawPathFunctional
import Theorems.hex_89.hex_cb.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactIndexStop
import Theorems.hex_35.hex_76.Thm_Kyprianou_Ch06_WorkerC_markedContactCountAdapted
import Theorems.hex_03.hex_50.Thm_Kyprianou_Ch06_WorkerC_markedContactRestartEvaluation
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
import Theorems.hex_06.hex_f5.Thm_Kyprianou_Ch06_locallyFiniteContactIndexNaturalStop
import Theorems.hex_a2.hex_25.Thm_Kyprianou_Ch06_markedCountCutVersion
import Theorems.hex_2e.hex_7f.Thm_Kyprianou_Ch06_stoppingVersionFromRationalCuts
open MeasureTheory ProbabilityTheory Filter Set Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem markedContactPrefixRegenerationNatural {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    ∀ (n k : Nat) (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))),
      MeasurableSet D → ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D ∧
        Y (n+k) w - Y n w ∈ B} =
      P {w | T n w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} *
        P {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
  sorry
end Kyprianou.Ch06
