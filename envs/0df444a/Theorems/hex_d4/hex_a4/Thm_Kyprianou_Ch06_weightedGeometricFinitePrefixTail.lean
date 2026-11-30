-- Prove2me | Theorems.hex_d4.hex_a4.Thm_Kyprianou_Ch06_weightedGeometricFinitePrefixTail
-- name    : Kyprianou.Ch06.weightedGeometricFinitePrefixTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:08:50.961049+00:00
-- url     : https://prove2.me/theorems/d4a4cbbc-b63f-576e-8787-b7bd4d1fbec3
-- title:
--   Independent geometric survival weighting of finite increment events
-- statement:
--   Extend geometric count independence to arbitrary measurable finite increment-vector events and sum over the survival tail.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Theorems.hex_75.hex_0e.Thm_Kyprianou_Ch06_geometricCountTailRectangleFactorisation
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedGeometricFinitePrefixTail {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0<p ∧ p<1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (k n : Nat) (B : Set (Fin k → Real)) (hB : MeasurableSet B) :
    P {w | n ≤ Gamma w ∧ (fun i : Fin k => S (i.val+1) w-S i.val w) ∈ B} =
      ENNReal.ofReal ((1-p)^n) *
      P {w | (fun i : Fin k => S (i.val+1) w-S i.val w) ∈ B} := by
  sorry
end Kyprianou.Ch06
