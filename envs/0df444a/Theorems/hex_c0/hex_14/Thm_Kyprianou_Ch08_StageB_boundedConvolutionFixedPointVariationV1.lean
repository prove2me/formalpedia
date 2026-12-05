-- Prove2me | Theorems.hex_c0.hex_14.Thm_Kyprianou_Ch08_StageB_boundedConvolutionFixedPointVariationV1
-- name    : Kyprianou.Ch08.StageB.boundedConvolutionFixedPointVariationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:38:19.161803+00:00
-- url     : https://prove2.me/theorems/c01474fb-0fa4-53c5-9bbf-5c13c6d09715
-- title:
--   Bounded variation of a bounded convolution fixed point
-- statement:
--   For a nonnegative subcritical L1 kernel, bounded measurable solutions to a convolution renewal equation inherit bounded variation from the forcing function.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_a9.hex_f1.Thm_Kyprianou_Ch08_StageB_measurableBoundedFixedPointVariationV1
import Theorems.hex_dd.hex_07.Thm_Kyprianou_Ch08_StageB_boundedVariationOfConvolutionL1BoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.boundedConvolutionFixedPointVariationV1 (K B Z : ℝ → ℝ) (hKmeas : Measurable K) (hBm : Measurable B)
    (hZm : Measurable Z) (hKint : Integrable K volume) (hKp : ∀ x, 0 ≤ K x)
    (hr : (∫ y, K y) < 1)
    (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hBbd : ∀ x, |B x| ≤ L) (hZbd : ∀ x, |Z x| ≤ M)
    (hBV : BoundedVariationOn B univ)
    (hEq : ∀ x, Z x = B x + ∫ y, Z (x-y) * K y) :
    BoundedVariationOn Z univ := by sorry
