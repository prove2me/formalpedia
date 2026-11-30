-- Prove2me | Theorems.hex_ca.hex_94.Thm_OAI_SevenEighths_Continuation_vertical_integral_eq_of_polynomial_gaussian_bound
-- name    : OAI.SevenEighths.Continuation.vertical_integral_eq_of_polynomial_gaussian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:22:44.052098+00:00
-- url     : https://prove2.me/theorems/ca9450ca-84e9-4a14-abb1-5fa207811f02
-- title:
--   Continuation: vertical integral eq of polynomial gaussian bound
-- statement:
--   The Continuation construction uses the vertical integral eq of polynomial gaussian bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/ContinuationPolynomialContour.lean#L70-L77
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/ContinuationPolynomialContour.lean#L70-L77

import Definitions.hex_e3.hex_66.Def_OAI_NumberTheory_DirichletL_ContinuationContour
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Definitions.hex_53.hex_f4.Def_OAI_NumberTheory_DirichletL_ContinuationPolynomialContour
set_option autoImplicit false
open OAI
noncomputable section
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology
open OAI.SevenEighths OAI.SevenEighths.Continuation

theorem OAI.SevenEighths.Continuation.vertical_integral_eq_of_polynomial_gaussian_bound (F : ℂ → ℂ)
    {a b C : ℝ} (n : ℕ) (hab : a ≤ b)
    (hhol : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ,
      ‖F ((x : ℂ)+y*I)‖ ≤ C*polynomialGaussian n y) :
    (∫ y : ℝ, F ((a : ℂ)+y*I)) = ∫ y : ℝ, F ((b : ℂ)+y*I) := by sorry
