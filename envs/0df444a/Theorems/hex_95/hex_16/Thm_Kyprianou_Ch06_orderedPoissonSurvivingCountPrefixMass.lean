-- Prove2me | Theorems.hex_95.hex_16.Thm_Kyprianou_Ch06_orderedPoissonSurvivingCountPrefixMass
-- name    : Kyprianou.Ch06.orderedPoissonSurvivingCountPrefixMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:19:44.531141+00:00
-- url     : https://prove2.me/theorems/95160f9a-f094-5fad-9fb9-c592048eb151
-- title:
--   Ordered surviving Poisson count prefix law
-- statement:
--   The full count-vector mass on a strictly ordered grid starting at zero, multiplied by the exponential survival weight, equals the full-rate count-vector mass multiplied by the geometric survival weight. Nonmonotone count vectors have zero mass.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Theorems.hex_11.hex_0d.Thm_Kyprianou_Ch06_poissonCountPrefixSurvivalWeights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem orderedPoissonSurvivingCountPrefixMass {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (rho lambda : Real) (hrho : 0 < rho ∧ rho ≤ 1) (hlambda : 0 < lambda)
    (Ns Nf : NNReal → Omega → Nat)
    (hpath : ∀ᵐ w ∂P, Ns 0 w = 0 ∧ Nf 0 w = 0 ∧
      Monotone (fun t => Ns t w) ∧ Monotone (fun t => Nf t w))
    (hs : ∀ (k : Nat) (t : Fin (k+1) → NNReal) (c : Fin k → Nat), StrictMono t →
      P {w | ∀ i, Ns (t i.succ) w - Ns (t i.castSucc) w = c i} =
        ∏ i : Fin k, poissonMeasure
          (ENNReal.ofReal (lambda * rho * ((t i.succ - t i.castSucc : NNReal) : Real))).toNNReal {c i})
    (hf : ∀ (k : Nat) (t : Fin (k+1) → NNReal) (c : Fin k → Nat), StrictMono t →
      P {w | ∀ i, Nf (t i.succ) w - Nf (t i.castSucc) w = c i} =
        ∏ i : Fin k, poissonMeasure
          (ENNReal.ofReal (lambda * ((t i.succ - t i.castSucc : NNReal) : Real))).toNNReal {c i})
    (k : Nat) (t : Fin (k+1) → NNReal) (ht : StrictMono t) (ht0 : t 0 = 0)
    (a : Fin (k+1) → Nat) :
    P {w | ∀ i, Ns (t i) w = a i} *
      ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * (t (Fin.last k) : Real))) =
    P {w | ∀ i, Nf (t i) w = a i} *
      ENNReal.ofReal (rho ^ a (Fin.last k)) := by
  sorry
end Kyprianou.Ch06
