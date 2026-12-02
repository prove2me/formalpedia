-- Prove2me | Theorems.hex_73.hex_0c.Thm_Kyprianou_Ch06_WorkerC1_meshCrossWeightedTailSandwich
-- name    : Kyprianou.Ch06.WorkerC1.meshCrossWeightedTailSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:32:49.840821+00:00
-- url     : https://prove2.me/theorems/730cc18f-ef5b-537a-a2bb-e709ce684868
-- title:
--   Two-sided cross-mesh weighted tail bound
-- statement:
--   At a finite maximum-contact epoch of mesh n, the expected product of its discount with the normalised discounted tail of mesh m lies between one minus the m normaliser times the squared discount expectation and that squared discount expectation.
-- source:
--   The weighted stopped-tail theorem applied to the m-mesh at a contact stopping time from the n-mesh.

import Mathlib
import Theorems.hex_5f.hex_65.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshWeightedTailBounds
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_89.hex_e8.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshUnitMeanPotential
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

theorem Kyprianou.Ch06.WorkerC1.meshCrossWeightedTailSandwich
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
    (d c : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hc : ∀ n, 0 < c n) (hclim : Tendsto c atTop (nhds 0))
    (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
      Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) :
    let D (n i : Nat) (w : Omega) : Real :=
      if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
    ∀ n m i,
      (1-(c m : Real)) * (∫ w, (D n i w)^2 ∂P) ≤
        (∫ w, D n i w * ((c m : Real) * ∑' j,
          if T n i w ≤ T m j w then D m j w else 0) ∂P) ∧
      (∫ w, D n i w * ((c m : Real) * ∑' j,
          if T n i w ≤ T m j w then D m j w else 0) ∂P) ≤
        ∫ w, (D n i w)^2 ∂P := by
  sorry
