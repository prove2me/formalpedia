-- Prove2me | Theorems.hex_7a.hex_2c.Thm_Kyprianou_Ch06_logarithmicWeightedCharacterRoots
-- name    : Kyprianou.Ch06.logarithmicWeightedCharacterRoots
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:17:22.70813+00:00
-- url     : https://prove2.me/theorems/7a2ccc0e-a337-5e9f-ad47-4b4077ff37e9
-- title:
--   Logarithmically weighted character convolution roots
-- statement:
--   Given a sequence of probability laws on a measurable additive commutative monoid, the logarithmically weighted finite intensity has probability-law convolution roots of every positive integer order, simultaneously for all bounded measurable multiplicative characters.
-- source:
--   Kyprianou (2006), Exercise 6.9(i), solution p. 334

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Theorems.hex_ed.hex_7a.Thm_Kyprianou_Ch06_finiteIntensityCompoundPoissonCharacterLaw
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem logarithmicWeightedCharacterRoots {E : Type} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (mu : Nat → Measure E) (hm : ∀ n, IsProbabilityMeasure (mu n))
    (m : Nat) (hm0 : 0 < m) :
    ∃ nu : Measure E, IsProbabilityMeasure nu ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂nu)^m =
          Complex.exp (-(∑' n : Nat, ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
            (1-∫ x, f x ∂mu n))) := by
  sorry
end Kyprianou.Ch06
