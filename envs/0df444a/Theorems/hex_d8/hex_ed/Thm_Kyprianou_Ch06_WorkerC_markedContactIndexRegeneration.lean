-- Prove2me | Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
-- name    : Kyprianou.Ch06.WorkerC.markedContactIndexRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:15:34.22399+00:00
-- url     : https://prove2.me/theorems/d8ed5900-7183-557c-9c30-e105d01b9e0f
-- title:
--   Killed regenerative sequence of indexed chronological maximum contacts
-- statement:
--   For an admissible independently marked maximum clock, the indexed chronological contact times are stopping times and the surviving time-height increment after the nth contact has the kth contact law, independently of stopped events, with the correct killing factor.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_03.hex_50.Thm_Kyprianou_Ch06_WorkerC_markedContactRestartEvaluation
import Theorems.hex_35.hex_76.Thm_Kyprianou_Ch06_WorkerC_markedContactCountAdapted
import Theorems.hex_89.hex_cb.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactIndexStop
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The chronological indexed contacts form a killed regenerative sequence;
the random exponential clock is not yet used to randomise the index. -/

theorem Kyprianou.Ch06.WorkerC.markedContactIndexRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    (∀ n, IsStopTime F (T n)) ∧
    (∀ n k : Nat, 0 < k → ∀ D : Set Omega,
      @MeasurableSet Omega (InformationAtStop F (T n)) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ w ∈ D ∧ Y (n+k) w - Y n w ∈ B} =
        P {w | T n w ≠ ⊤ ∧ w ∈ D} * P {w | T k w ≠ ⊤ ∧ Y k w ∈ B}) := by
  sorry
