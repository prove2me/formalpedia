-- Prove2me | Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
-- name    : Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:07:37.289789+00:00
-- url     : https://prove2.me/theorems/a04d8b31-a73e-5b72-8f30-d73d7daacb51
-- title:
--   Common measurable raw greedy mesh and restart recursion
-- statement:
--   The greedy contact epochs have a common measurable raw path representation. At any finite stopping time which is a maximum contact almost surely, translating the same raw mesh of the fresh increments by the stopping time gives the greedy successor recursion on the original contact set.
-- source:
--   Common raw mesh formula, normalised stopped Lévy law and strict contact translation.

import Theorems.hex_69.hex_fd.Thm_Kyprianou_Ch06_WorkerC1_strictContactSuccessorTranslation
import Theorems.hex_96.hex_90.Thm_Kyprianou_Ch06_WorkerC1_rawTripleRegeneration
import Theorems.hex_1c.hex_13.Thm_Kyprianou_Ch06_WorkerC1_fixedRawGreedyMeshFormula
import Theorems.hex_de.hex_ed.Thm_Kyprianou_Ch06_WorkerC1_rawClockFromMeshEpochLimits
import Theorems.hex_79.hex_f3.Thm_Kyprianou_Ch06_WorkerC1_rawDrawdownOnCadlagPaths
import Theorems.hex_30.hex_da.Thm_Kyprianou_Ch06_WorkerC1_normalisedFiniteStopLevyLaw
import Theorems.hex_a3.hex_88.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshTranslatedCountLimit
import Theorems.hex_02.hex_41.Thm_Kyprianou_Ch06_WorkerC1_maximumRestartAtContact
import Theorems.hex_55.hex_2b.Thm_Kyprianou_Ch06_WorkerC1_delayedEpochPrefixCount
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshRestart
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w})) :
    ∃ H : Nat → Nat → (NNReal → Real) → WithTop NNReal,
      (∀ n i, Measurable (H n i)) ∧
      (∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) = T n i w) ∧
      ∀ (tau : Omega → WithTop NNReal), IsStopTime F tau →
        (∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w) →
        ∀ᵐ w ∂P, tau w ≠ ⊤ →
          let Y := fun u => X ((tau w).untopD 0+u) w-X ((tau w).untopD 0) w
          let y := fun n i => tau w + H n i Y
          (∀ n, y n 0 = tau w) ∧
          ∀ n i, y n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | y n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
              r ∈ MaximumContactTimes X w}) := by
  sorry
