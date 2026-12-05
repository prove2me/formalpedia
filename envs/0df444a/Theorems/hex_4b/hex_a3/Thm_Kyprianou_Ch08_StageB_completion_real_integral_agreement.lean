-- Prove2me | Theorems.hex_4b.hex_a3.Thm_Kyprianou_Ch08_StageB_completion_real_integral_agreement
-- name    : Kyprianou.Ch08.StageB.completion_real_integral_agreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:37:43.771243+00:00
-- url     : https://prove2.me/theorems/4ba3ce25-4b5a-56fa-baeb-1dba640b618e
-- title:
--   The completed and original integrals of a real random variable agree
-- statement:
--   A real random variable measurable for the completed sample-space measure has the same real integral and nonnegative integral on the completed and original sample spaces.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

/-- A real random variable measured on the completed sample space
    has the same ordinary and nonnegative integrals on the original space. -/

theorem Kyprianou.Ch08.StageB.completion_real_integral_agreement {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ)
    (hf : Measurable (fun w : NullMeasurableSpace Ω P => f w)) :
    (∫ w : NullMeasurableSpace Ω P, f w ∂P.completion) = ∫ w, f w ∂P ∧
    (∫⁻ w : NullMeasurableSpace Ω P, ENNReal.ofReal (f w) ∂P.completion) =
      ∫⁻ w, ENNReal.ofReal (f w) ∂P := by sorry
