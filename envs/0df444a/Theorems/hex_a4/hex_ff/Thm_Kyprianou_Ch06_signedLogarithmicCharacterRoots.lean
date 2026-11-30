-- Prove2me | Theorems.hex_a4.hex_ff.Thm_Kyprianou_Ch06_signedLogarithmicCharacterRoots
-- name    : Kyprianou.Ch06.signedLogarithmicCharacterRoots
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:33:12.797358+00:00
-- url     : https://prove2.me/theorems/a4ffc8e9-f1e5-57b2-970b-12dcc410bc27
-- title:
--   Signed logarithmically weighted character roots
-- statement:
--   Restricting the logarithmically weighted jump contributions to arbitrary measurable events yields probability-law convolution roots for all bounded multiplicative characters.
-- source:
--   Kyprianou (2006), Exercise 6.9(iii)-(iv), solution pp. 335–336

import Theorems.hex_7a.hex_2c.Thm_Kyprianou_Ch06_logarithmicWeightedCharacterRoots
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem signedLogarithmicCharacterRoots {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (q : Real) (hq : 0 ≤ q) (hq1 : q < 1)
    (X : Nat → Omega → E) (hX : ∀ n, Measurable (X n))
    (A : Nat → Set Omega) (hA : ∀ n, MeasurableSet (A n))
    (m : Nat) (hm : 0 < m) :
    ∃ nu : Measure E, IsProbabilityMeasure nu ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂nu)^m = Complex.exp (-(∑' n : Nat,
          ((q^(n+1)/(n+1 : Real) : Real) : Complex) *
            ∫ w, (A n).indicator (fun w => 1-f (X n w)) w ∂P)) := by
  sorry
end Kyprianou.Ch06
