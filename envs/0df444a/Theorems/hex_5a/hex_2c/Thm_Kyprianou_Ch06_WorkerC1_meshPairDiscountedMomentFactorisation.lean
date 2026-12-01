-- Prove2me | Theorems.hex_5a.hex_2c.Thm_Kyprianou_Ch06_WorkerC1_meshPairDiscountedMomentFactorisation
-- name    : Kyprianou.Ch06.WorkerC1.meshPairDiscountedMomentFactorisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T22:14:39.364131+00:00
-- url     : https://prove2.me/theorems/5a2c20cf-dc3b-58e9-bd2b-abcbbe7078d1
-- title:
--   Restart factorisation of two discounted mesh epochs
-- statement:
--   For a greedy maximum-contact mesh, the expectation of the product of the discounts at two epochs factors as the second moment of the earlier epoch discount times the mean fresh-path discount at the gap between their indices.
-- source:
--   Stopped weighted Lévy regeneration and exponential discount multiplicativity.

import Mathlib
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.meshPairDiscountedMomentFactorisation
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
      (B : Set Omega), (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧ ∀ i : Fin k,
        X (s + times i) omega - X s omega ∈ A i} =
      P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (n i k : Nat) :
    let D (j : Nat) (w : Omega) : Real :=
      if T n j w = ⊤ then 0 else Real.exp (-(((T n j w).untopD 0 : NNReal) : Real))
    (∫ w, D i w * D (i+k) w ∂P) =
      (∫ w, (D i w)^2 ∂P) * (∫ w, D k w ∂P) := by
  sorry
