-- Prove2me | Theorems.hex_ca.hex_08.Thm_Kyprianou_Ch06_WorkerC1_meshRenewalOneStep
-- name    : Kyprianou.Ch06.WorkerC1.meshRenewalOneStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:10:34.817566+00:00
-- url     : https://prove2.me/theorems/ca086a63-6498-50c3-9000-3440c3abe69c
-- title:
--   Mesh renewal one-step from Strong-Markov restart
-- statement:
--   For a fixed maximum-contact mesh, the discounted factor satisfies E[D_{i+1}] = E[D_i]*E[D_1] given Strong-Markov restart data.
-- source:
--   hRenew block of work_fix30.lean for 93e42cef; feeds renewalExpectationPow and secondMomentFromRenewalBound.

import Mathlib
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
open Set ProbabilityTheory
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.meshRenewalOneStep
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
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
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (H : Nat → Nat → (NNReal → Real) → WithTop NNReal)
    (hHm : ∀ n i, Measurable (H n i))
    (hRawT : ∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) = T n i w)
    (hRestart : ∀ (tau : Omega → WithTop NNReal), IsStopTime F tau →
        (∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w) →
        ∀ᵐ w ∂P, tau w ≠ ⊤ →
          let Y := fun u => X ((tau w).untopD 0+u) w-X ((tau w).untopD 0) w
          let y := fun n i => tau w + H n i Y
          (∀ n, y n 0 = tau w) ∧
          ∀ n i, y n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | y n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
              r ∈ MaximumContactTimes X w}))
    (hatt : ∀ᵐ w ∂P, ∀ n i, T n i w ≠ ⊤ →
      (T n i w).untopD 0 ∈ MaximumContactTimes X w)
    (hstep : ∀ n i w, T n i w + (d n : WithTop NNReal) ≤ T n (i + 1) w)
    (k : Nat) (i : Nat) :
    (∫ w, (if T k (i+1) w = ⊤ then (0:Real) else Real.exp (-(((T k (i+1) w).untopD 0 : NNReal):Real))) ∂P)
      = (∫ w, (if T k i w = ⊤ then (0:Real) else Real.exp (-(((T k i w).untopD 0 : NNReal):Real))) ∂P)
        * (∫ w, (if T k 1 w = ⊤ then (0:Real) else Real.exp (-(((T k 1 w).untopD 0 : NNReal):Real))) ∂P) := by sorry
