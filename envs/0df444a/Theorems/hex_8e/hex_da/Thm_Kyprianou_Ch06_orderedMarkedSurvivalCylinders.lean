-- Prove2me | Theorems.hex_8e.hex_da.Thm_Kyprianou_Ch06_orderedMarkedSurvivalCylinders
-- name    : Kyprianou.Ch06.orderedMarkedSurvivalCylinders
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T00:18:16.319331+00:00
-- url     : https://prove2.me/theorems/8edaef60-8567-5324-b73d-68d7576d3908
-- title:
--   Ordered marked survival cylinders agree
-- statement:
--   Condition on each finite count vector, extend the weighted mark rectangle identity to the generated sigma algebra, and sum the count partition to identify all alive marked cylinders on an ordered grid.
-- source:
--   Kyprianou (2006), Chapter 6

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Theorems.hex_11.hex_0d.Thm_Kyprianou_Ch06_poissonCountPrefixSurvivalWeights
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem orderedMarkedSurvivalCylinders
    (rho lambda : Real)
    (hRho : 0 < rho ∧ rho ≤ 1)
    (hLambda : 0 < lambda)
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Nslow Nfast : NNReal → Omega → Nat)
    (Yslow Yfast : Nat → Omega → NNReal)
    (killTime : Omega → WithTop NNReal)
    (geometricCount : Omega → WithTop Nat)
    (hKillMeas : Measurable killTime)
    (hGeomMeas : Measurable geometricCount)
    (hSlowMeas : ∀ t, Measurable (Nslow t))
    (hFastMeas : ∀ t, Measurable (Nfast t))
    (hSlowMarkMeas : ∀ n, Measurable (Yslow n))
    (hFastMarkMeas : ∀ n, Measurable (Yfast n))
    (hCountPaths : ∀ᵐ omega ∂P,
      Nslow 0 omega = 0 ∧ Nfast 0 omega = 0 ∧
      Monotone (fun t => Nslow t omega) ∧
      Monotone (fun t => Nfast t omega) ∧
      (∀ t, ContinuousWithinAt (fun s => Nslow s omega) (Set.Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => Nfast s omega) (Set.Ici t) t))
    (hSlow : ∀ t : NNReal, ∀ n : Nat,
      P {omega | Nslow t omega = n} =
        ProbabilityTheory.poissonMeasure
          (ENNReal.ofReal (lambda * rho * (t : Real))).toNNReal {n})
    (hFast : ∀ t : NNReal, ∀ n : Nat,
      P {omega | Nfast t omega = n} =
        ProbabilityTheory.poissonMeasure
          (ENNReal.ofReal (lambda * (t : Real))).toNNReal {n})
    (hKill : ∀ t : NNReal,
      P {omega | (t : WithTop NNReal) < killTime omega} =
        ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * (t : Real))))
    (hGeom : ∀ n : Nat,
      P {omega | geometricCount omega = (n : WithTop Nat)} =
        ENNReal.ofReal ((1-rho) * rho ^ n))
    (hGeomInfinity :
      P {omega | geometricCount omega = ⊤} =
        if rho = 1 then 1 else 0)
    (hMarkLaw : ∀ k : Nat, ∀ A : Fin k → Set NNReal,
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k, Yslow i omega ∈ A i} =
        P {omega | ∀ i : Fin k, Yfast i omega ∈ A i})
    (hSlowCountIncrements : ∀ (k : Nat)
      (times : Fin (k + 1) → NNReal) (counts : Fin k → Nat),
      StrictMono times →
      P {omega | ∀ i : Fin k,
        Nslow (times i.succ) omega -
          Nslow (times i.castSucc) omega = counts i} =
        ∏ i : Fin k,
          ProbabilityTheory.poissonMeasure
            (ENNReal.ofReal (lambda * rho *
              (((times i.succ - times i.castSucc) : NNReal) : Real))).toNNReal
              {counts i})
    (hFastCountIncrements : ∀ (k : Nat)
      (times : Fin (k + 1) → NNReal) (counts : Fin k → Nat),
      StrictMono times →
      P {omega | ∀ i : Fin k,
        Nfast (times i.succ) omega -
          Nfast (times i.castSucc) omega = counts i} =
        ∏ i : Fin k,
          ProbabilityTheory.poissonMeasure
            (ENNReal.ofReal (lambda *
              (((times i.succ - times i.castSucc) : NNReal) : Real))).toNNReal
              {counts i})
    (hSlowIndependence : ∀ (m k : Nat)
      (times : Fin m → NNReal) (counts : Fin m → Nat)
      (u : NNReal) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      P {omega | (∀ j : Fin m,
          Nslow (times j) omega = counts j) ∧
        (u : WithTop NNReal) < killTime omega ∧
        (∀ i : Fin k, Yslow i omega ∈ A i)} =
        P {omega | ∀ j : Fin m,
          Nslow (times j) omega = counts j} *
        P {omega | (u : WithTop NNReal) < killTime omega} *
        P {omega | ∀ i : Fin k, Yslow i omega ∈ A i})
    (hFastIndependence : ∀ (m k : Nat)
      (times : Fin m → NNReal) (counts : Fin m → Nat)
      (z : WithTop Nat) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      P {omega | (∀ j : Fin m,
          Nfast (times j) omega = counts j) ∧
        geometricCount omega = z ∧
        (∀ i : Fin k, Yfast i omega ∈ A i)} =
        P {omega | ∀ j : Fin m,
          Nfast (times j) omega = counts j} *
        P {omega | geometricCount omega = z} *
        P {omega | ∀ i : Fin k, Yfast i omega ∈ A i})
    (k : Nat) (times : Fin (k+1) → NNReal)
    (ht : StrictMono times) (ht0 : times 0 = 0)
    (B : Fin (k+1) → Set NNReal) (hB : ∀ i, MeasurableSet (B i)) :
    P {w | ∀ i : Fin (k+1),
      (times i : WithTop NNReal) < killTime w ∧
      (∑ j ∈ Finset.range (Nslow (times i) w), Yslow j w) ∈ B i} =
    P {w | ∀ i : Fin (k+1),
      (Nfast (times i) w : WithTop Nat) ≤ geometricCount w ∧
      (∑ j ∈ Finset.range (Nfast (times i) w), Yfast j w) ∈ B i} := by
  sorry
end Kyprianou.Ch06
