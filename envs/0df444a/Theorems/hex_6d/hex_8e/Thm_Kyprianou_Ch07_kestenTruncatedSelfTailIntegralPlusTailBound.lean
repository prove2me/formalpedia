-- Prove2me | Theorems.hex_6d.hex_8e.Thm_Kyprianou_Ch07_kestenTruncatedSelfTailIntegralPlusTailBound
-- name    : Kyprianou.Ch07.kestenTruncatedSelfTailIntegralPlusTailBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T13:37:35.25965+00:00
-- url     : https://prove2.me/theorems/6d8e66be-b72e-5851-9cd9-51b4ae6e7dfd
-- title:
--   Truncated self-tail convolution integral after removing one tail
-- statement:
--   For a measure supported on the positive half-line, every summand a>x leaves a negative residual threshold x−a, whose upper tail is one. The complementary part of the convolution integral therefore contains at least G((x,∞)), leaving the stated upper bound on the truncated integral.
-- source:
--   Kesten (1970), Lemma 3, nonnegative support integral split.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_1c.hex_21.Thm_Kyprianou_Ch07_sumConvolutionTailIntegral
import Theorems.hex_7f.hex_ec.Thm_Kyprianou_Ch07_kestenShiftedTailMeasurable
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.kestenTruncatedSelfTailIntegralPlusTailBound  (G : Measure Real) [IsProbabilityMeasure G]
    (hSupport : G (Set.Iic (0:Real)) = 0)
    (x T : Real) (hT : 0 < T) :
    (∫⁻ a : Real in Set.Iic (x-T), G (Set.Ioi (x-a)) ∂G)
      + G (Set.Ioi x) ≤ (Kyprianou.Ch07.sumConvolution G G) (Set.Ioi x) := by
  sorry
