-- Prove2me | Theorems.hex_4d.hex_3b.Thm_Kyprianou_Ch06_firstLadderSurvivalMaximumZero
-- name    : Kyprianou.Ch06.firstLadderSurvivalMaximumZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:04:31.61181+00:00
-- url     : https://prove2.me/theorems/4d3b5d90-4e4c-5f1c-8e60-b7fcff55deeb
-- title:
--   First ladder survival and zero maximum index
-- statement:
--   The probability of no strict ascending ladder epoch by the geometric time is the probability of zero first-maximum index. Its complement is the finite ladder hit event, and positive hit and zero-clock masses give a parameter strictly between zero and one.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.ConditionallyCompleteLattice.Finset
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Kyprianou.Ch06
theorem firstLadderSurvivalMaximumZero {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (N : Omega → WithTop Nat) (hN : Measurable N)
    (hdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (K : Omega → Nat) (hK : ∀ w, K w = sInf {j : Nat | j ≤ Gamma w ∧
      S j w = sSup ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})})
    (hHit : 0 < P {w | N w ≠ ⊤ ∧ (N w).untopD 0 ≤ Gamma w})
    (hG0 : 0 < P {w | Gamma w=0}) :
    let rho := P {w | (Gamma w : WithTop Nat) < N w}
    rho = P {w | K w=0} ∧ 0 < rho ∧ rho < 1 ∧
      P {w | N w ≠ ⊤ ∧ (N w).untopD 0 ≤ Gamma w} = 1-rho := by
  sorry
end Kyprianou.Ch06
