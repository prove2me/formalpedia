-- Prove2me | Theorems.hex_71.hex_6c.Thm_Kyprianou_Ch06_geometricIIDMarkSumTransform
-- name    : Kyprianou.Ch06.geometricIIDMarkSumTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:30:46.865898+00:00
-- url     : https://prove2.me/theorems/716c6164-cbe3-5317-8910-b9f2310a68f4
-- title:
--   Geometric iid mark sum character transform
-- statement:
--   Under the exact geometric count and iid mark rectangle laws, the stopped additive sum has the geometric resolvent for every bounded measurable multiplicative character.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii)–(v)

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricIIDMarkSumTransform {E : Type} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    (mu : Measure E) [IsProbabilityMeasure mu]
    (Q : Measure (Nat × (Nat → E))) [IsProbabilityMeasure Q]
    (r : ENNReal) (hr : 0 < r) (hr1 : r < 1)
    (hc : ∀ k : Nat, Q {z | z.1=k} = r*(1-r)^k)
    (hm : ∀ i (A : Set E), MeasurableSet A → Q {z | z.2 i∈A}=mu A)
    (hi : ∀ k (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, z.2 i∈A i} = ∏ i : Fin k, Q {z | z.2 i∈A i})
    (hind : ∀ k m (A : Fin m → Set E), (∀ i, MeasurableSet (A i)) →
      Q {z | z.1=k ∧ ∀ i : Fin m, z.2 i∈A i} =
        Q {z | z.1=k} * Q {z | ∀ i : Fin m, z.2 i∈A i})
    (f : E → Complex) (hf : Measurable f) (hb : ∀ x, ‖f x‖≤1)
    (h0 : f 0=1) (hadd : ∀ x y, f (x+y)=f x*f y) :
    (∫ z, f (∑ i ∈ Finset.range z.1, z.2 i) ∂Q) =
      (↑r.toReal : Complex) / (1-(↑(1-r).toReal : Complex)*(∫ x, f x ∂mu)) := by
  sorry
end Kyprianou.Ch06
