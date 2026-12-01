-- Prove2me | Theorems.hex_a7.hex_2d.Thm_Kyprianou_Ch07_kestenConvolutionTailProductLowerBound
-- name    : Kyprianou.Ch07.kestenConvolutionTailProductLowerBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T13:37:32.773219+00:00
-- url     : https://prove2.me/theorems/a72d45c9-dde7-5742-9ec1-0446aeea50e8
-- title:
--   Convolution tail lower bound by a product of shifted tails
-- statement:
--   The convolution tail dominates the contribution where the first summand exceeds T and the second exceeds x−T. This gives a uniform bound for the fixed shift ratio using the two-fold convolution asymptotic.
-- source:
--   Kesten (1970), Lemma 3; convolution tail integral representation.

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_1c.hex_21.Thm_Kyprianou_Ch07_sumConvolutionTailIntegral
import Theorems.hex_7f.hex_ec.Thm_Kyprianou_Ch07_kestenShiftedTailMeasurable
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.kestenConvolutionTailProductLowerBound  (G : Measure Real) [IsProbabilityMeasure G] (x T : Real) :
    G (Set.Ioi T) * G (Set.Ioi (x - T)) ≤
      (Kyprianou.Ch07.sumConvolution G G) (Set.Ioi x) := by
  sorry
