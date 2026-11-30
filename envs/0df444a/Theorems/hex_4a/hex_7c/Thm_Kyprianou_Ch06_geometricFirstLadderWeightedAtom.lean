-- Prove2me | Theorems.hex_4a.hex_7c.Thm_Kyprianou_Ch06_geometricFirstLadderWeightedAtom
-- name    : Kyprianou.Ch06.geometricFirstLadderWeightedAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:25:26.296136+00:00
-- url     : https://prove2.me/theorems/4a7cd5a7-d0b7-5a36-97be-1db989c65046
-- title:
--   Geometric survival weighting of first strict ladder marks
-- statement:
--   For each finite first strict ladder epoch, factor the independent geometric survival weight against its arbitrary measurable time-position mark event.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii)–(v)

import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Theorems.hex_75.hex_0e.Thm_Kyprianou_Ch06_geometricCountTailRectangleFactorisation
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricFirstLadderWeightedAtom {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat) (N : Omega → WithTop Nat)
    (p : Real) (hp : 0<p ∧ p<1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hNdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (k : Nat) (A : Set (Nat × Real)) (hA : MeasurableSet A) :
    P {w | k ≤ Gamma w ∧ N w=(k:WithTop Nat) ∧ (k,S k w)∈A} =
      ENNReal.ofReal ((1-p)^k)*P {w | N w=(k:WithTop Nat) ∧ (k,S k w)∈A} := by
  sorry
end Kyprianou.Ch06
