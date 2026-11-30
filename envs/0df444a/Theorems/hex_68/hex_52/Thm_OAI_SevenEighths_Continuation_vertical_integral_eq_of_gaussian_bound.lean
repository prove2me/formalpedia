-- Prove2me | Theorems.hex_68.hex_52.Thm_OAI_SevenEighths_Continuation_vertical_integral_eq_of_gaussian_bound
-- name    : OAI.SevenEighths.Continuation.vertical_integral_eq_of_gaussian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:52:29.028008+00:00
-- url     : https://prove2.me/theorems/6852b3ee-0c38-4d13-894c-7b3d1ee86f8e
-- title:
--   Continuation: vertical integral eq of gaussian bound
-- statement:
--   The Continuation construction uses the vertical integral eq of gaussian bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/ContinuationContour.lean#L64-L81
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/ContinuationContour.lean#L64-L81

import Definitions.hex_68.hex_2e.Def_OAI_NumberTheory_DirichletL_ContinuationInversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Definitions.hex_e3.hex_66.Def_OAI_NumberTheory_DirichletL_ContinuationContour
set_option autoImplicit false
open OAI
noncomputable section
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology
open OAI.SevenEighths OAI.SevenEighths.Continuation

theorem OAI.SevenEighths.Continuation.vertical_integral_eq_of_gaussian_bound (F : ℂ → ℂ) {a b C : ℝ}
    (hab : a ≤ b) (hhol : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ,
      ‖F ((x : ℂ) + y * I)‖ ≤ C * Real.exp (-(y ^ 2))) :
    (∫ y : ℝ, F ((a : ℂ) + y * I)) = ∫ y : ℝ, F ((b : ℂ) + y * I) := by sorry
