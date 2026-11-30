-- Prove2me | Theorems.hex_4e.hex_09.Thm_Kyprianou_Ch06_complementaryConvolutionCoefficientUniqueness
-- name    : Kyprianou.Ch06.complementaryConvolutionCoefficientUniqueness
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:32:52.810764+00:00
-- url     : https://prove2.me/theorems/4e09c410-244f-480a-a1f6-8cc0804ea10c
-- title:
--   Complementary convolution coefficient uniqueness
-- statement:
--   Normalized sequences of finite spatial measures with disjoint complementary support at every positive time degree are uniquely determined by their convolution coefficient sequence.
-- source:
--   Kyprianou (2006), Exercise 6.9(iii)-(iv), solution pp. 335–336

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem complementaryConvolutionCoefficientUniqueness (a b c d : Nat → Measure Real)
    (ha : ∀ n, IsFiniteMeasure (a n)) (hb : ∀ n, IsFiniteMeasure (b n))
    (hc : ∀ n, IsFiniteMeasure (c n)) (hd : ∀ n, IsFiniteMeasure (d n))
    (h0a : a 0 = Measure.dirac 0) (h0b : b 0 = Measure.dirac 0)
    (h0c : c 0 = Measure.dirac 0) (h0d : d 0 = Measure.dirac 0)
    (U : Set Real) (hU : MeasurableSet U)
    (hsa : ∀ n > 0, ∀ᵐ x ∂a n, x ∈ U)
    (hsb : ∀ n > 0, ∀ᵐ x ∂b n, x ∈ Uᶜ)
    (hsc : ∀ n > 0, ∀ᵐ x ∂c n, x ∈ U)
    (hsd : ∀ n > 0, ∀ᵐ x ∂d n, x ∈ Uᶜ)
    (he : ∀ n : Nat, (∑ i ∈ Finset.range (n+1), (a i).conv (b (n-i))) =
        ∑ i ∈ Finset.range (n+1), (c i).conv (d (n-i))) :
    ∀ n, a n = c n ∧ b n = d n := by
  sorry
end Kyprianou.Ch06
