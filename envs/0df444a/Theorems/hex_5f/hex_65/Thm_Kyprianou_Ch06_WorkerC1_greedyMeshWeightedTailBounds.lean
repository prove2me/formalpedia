-- Prove2me | Theorems.hex_5f.hex_65.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshWeightedTailBounds
-- name    : Kyprianou.Ch06.WorkerC1.greedyMeshWeightedTailBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:14:59.23319+00:00
-- url     : https://prove2.me/theorems/5f65d15b-b5fd-5a51-890a-e947bfc2f1e2
-- title:
--   Weighted greedy mesh tail expectation bounds at a contact stop
-- statement:
--   For an upward closed filter whose selected and rejected epochs bracket a contact stopping time, the expected normalised filtered discounted potential, weighted by a bounded nonnegative function of that time on a stopped event, lies between one minus the normalisation times the expected weighted stopped discount and the expected weighted stopped discount.
-- source:
--   Pathwise interlacing and the stopped weighted product law.

import Theorems.hex_67.hex_66.Thm_Kyprianou_Ch06_WorkerC1_filteredGreedyDiscountTail
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Mathlib
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_e2.hex_71.Thm_Kyprianou_Ch06_WorkerC1_normalisedRenewalDiscountExpectation
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_de.hex_79.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshDiscountGeometricBound
import Theorems.hex_fb.hex_16.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshMeasurableIntegrable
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

theorem Kyprianou.Ch06.WorkerC1.greedyMeshWeightedTailBounds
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
    (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n) (hc : ∀ n, 0 < c n)
    (hclim : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal)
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
    (hMean : ∀ n, (∫ w, (c n : Real) * ∑' i,
      (if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))) ∂P) = 1)
    (n : Nat) (tau : Omega → WithTop NNReal) (hTau : IsStopTime F tau)
    (hContact : ∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w)
    (E : Set Omega) (hEm : MeasurableSet E)
    (hE : ∀ s : NNReal, MeasurableSet[F s] (E ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (p : Omega → WithTop NNReal → Prop) [∀ w, DecidablePred (p w)]
    (hp : ∀ w a b, a ≤ b → p w a → p w b)
    (hpm : ∀ i, MeasurableSet {w | p w (T n i w)})
    (hBracket : ∀ᵐ w ∂P,
      (∀ i, p w (T n i w) → tau w ≤ T n i w) ∧
      (∀ i, ¬p w (T n i w) → T n i w ≤ tau w) ∧
      (tau w ≠ ⊤ → ∃ i, p w (T n i w)))
    (u : WithTop NNReal → Real) (hum : Measurable u)
    (hub : ∀ s, 0 ≤ u s ∧ u s ≤ 1) :
    let f (s : WithTop NNReal) : Real :=
      if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
    let B (w : Omega) : Real := (c n : Real) * ∑' i, if p w (T n i w) then f (T n i w) else 0
    (1-(c n : Real)) * (∫ w in E, u (tau w)*f (tau w) ∂P) ≤
      (∫ w in E, u (tau w)*B w ∂P) ∧
    (∫ w in E, u (tau w)*B w ∂P) ≤ ∫ w in E, u (tau w)*f (tau w) ∂P := by
  sorry
