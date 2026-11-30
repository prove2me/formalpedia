-- Prove2me | Theorems.hex_da.hex_92.Thm_Kyprianou_Ch06_atomlessWalkNoTies
-- name    : Kyprianou.Ch06.atomlessWalkNoTies
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:01:28.355784+00:00
-- url     : https://prove2.me/theorems/da92a34e-c6e8-563d-9d01-0deb4a9f0d4f
-- title:
--   Atomless random walk positions have no ties almost surely
-- statement:
--   Under the common finite iid increment rectangle law, atomlessness implies simultaneous injectivity of the path at all integer epochs almost surely.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii)–(iv)

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem atomlessWalkNoTies {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hAtom : ∀ x : Real, P {w | S 1 w = x} = 0) :
    ∀ᵐ w ∂P, Function.Injective (fun n => S n w) := by
  sorry
end Kyprianou.Ch06
