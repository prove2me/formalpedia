-- Prove2me | Theorems.hex_7f.hex_f5.Thm_Kyprianou_Ch06_geometricProductWalk
-- name    : Kyprianou.Ch06.geometricProductWalk
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:16:03.285238+00:00
-- url     : https://prove2.me/theorems/7ff5ceef-b737-5026-bad4-3a325e81d052
-- title:
--   Product construction for an independent geometric walk clock
-- statement:
--   Use the explicit product law to preserve the marginal and iid rectangle probabilities and give the independent geometric horizon.
-- source:
--   Kyprianou (2006), Exercise 6.8, discrete-to-continuous proof

import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricProductWalk {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (p : Real) (hp : 0<p ∧ p<1) :
    let Q := P.prod (geometricMeasure (⟨p,hp.1.le,hp.2.le⟩ : unitInterval))
    IsProbabilityMeasure Q ∧
      Q.map Prod.fst=P ∧
      (∀ n : Nat, Measurable (fun z : Omega × Nat => S n z.1)) ∧
      (∀ᵐ z ∂Q, S 0 z.1=0) ∧
      (∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q {z | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1 ∈ A i} =
          ∏ i : Fin k, Q {z | S 1 z.1 ∈ A i}) ∧
      (∀ n : Nat, Q {z | z.2=n}=ENNReal.ofReal (p*(1-p)^n)) ∧
      (∀ (n k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
        Q {z | z.2=n ∧ ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i} =
          Q {z | z.2=n} * Q {z | ∀ i : Fin k, S (i.val+1) z.1-S i.val z.1∈A i}) := by
  sorry
end Kyprianou.Ch06
