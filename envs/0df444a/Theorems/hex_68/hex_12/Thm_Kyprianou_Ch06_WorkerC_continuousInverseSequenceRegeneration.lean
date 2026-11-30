-- Prove2me | Theorems.hex_68.hex_12.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegeneration
-- name    : Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:44:12.592703+00:00
-- url     : https://prove2.me/theorems/68126308-48cd-4518-9ece-64f300a09ae2
-- title:
--   Countable inverse-clock sequence regeneration on survival
-- statement:
--   For a continuous admissible local clock, the law of the entire countable sequence of residual inverse-time increments on survival at a deterministic level factors as the survival probability times the original inverse sequence law, with truncated subtraction on killed coordinates.
-- source:
--   Kyprianou Chapter 6 Corollary 6.11

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The entire countable sequence of inverse-clock increments regenerates
on survival at a deterministic level. The default zero after killing is
handled by truncated subtraction. -/

theorem Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s : NNReal) (q : Nat → NNReal)
    (B : Set (Nat → NNReal)) (hB : MeasurableSet B) :
    let R (r : NNReal) (w : Omega) := (inverseLocalTime L r w).untopD 0
    P {w | inverseLocalTime L s w ≠ ⊤ ∧
      (fun n => R (s+q n) w-R s w) ∈ B} =
      P {w | inverseLocalTime L s w ≠ ⊤} *
        P {w | (fun n => R (q n) w) ∈ B} := by
  sorry
