-- Prove2me | Theorems.hex_90.hex_56.Thm_Kyprianou_Ch06_Bridges_disjointMarkedArrivalClockLawsV1
-- name    : Kyprianou.Ch06.Bridges.disjointMarkedArrivalClockLawsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:03:09.857443+00:00
-- url     : https://prove2.me/theorems/905688bf-0b57-55e9-9ba2-b359deb2b2bb
-- title:
--   Disjoint finite marked Poisson arrival clock laws
-- statement:
--   Disjoint finite mark regions have measurable monotone count clocks. Their joint survival event agrees almost surely with the two zero-count events, whose probability is the product of the two exponential tails. The joint-tail marginal and independence theorems identify both extended laws and prove independence. At zero the counts vanish simultaneously almost surely, giving strictly positive extended arrival times even for zero intensities.
-- source:
--   Kyprianou (2006), Lemma 6.18, pp.160–161

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_8f.hex_2e.Thm_Kyprianou_Ch06_monotoneCountArrivalAEMeasurableV1
import Theorems.hex_28.hex_1b.Thm_Kyprianou_Ch06_twoClockSurvivalAeZeroCountsV1
import Theorems.hex_60.hex_c6.Thm_Kyprianou_Ch06_disjointMarkedZeroCountsJointExponential
import Theorems.hex_64.hex_0a.Thm_Kyprianou_Ch06_jointExponentialTailMarginalsV1
import Theorems.hex_2b.hex_81.Thm_Kyprianou_Ch06_pairClockIndepOfJointSurvivalV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Disjoint finite-intensity restrictions yield independent arrival clocks,
including zero-rate clocks at infinity. -/
theorem Kyprianou.Ch06.Bridges.disjointMarkedArrivalClockLawsV1 {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (B D : Set E) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBD : Disjoint B D) (hFB : n B < ⊤) (hFD : n D < ⊤) :
    let f : Omega → WithTop NNReal := fun w =>
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N w u B})
    let g : Omega → WithTop NNReal := fun w =>
      sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
        {u : NNReal | 0 < u ∧ 0 < N w u D})
    AEMeasurable f P ∧ AEMeasurable g P ∧ IndepFun f g P ∧
    (∀ s : NNReal, P {w | (s : WithTop NNReal) < f w} =
      ENNReal.ofReal (Real.exp (-((n B).toReal * (s : Real))))) ∧
    (∀ t : NNReal, P {w | (t : WithTop NNReal) < g w} =
      ENNReal.ofReal (Real.exp (-((n D).toReal * (t : Real))))) ∧
    (∀ᵐ w ∂P, (0 : WithTop NNReal) < f w ∧ 0 < g w) := by
  sorry
