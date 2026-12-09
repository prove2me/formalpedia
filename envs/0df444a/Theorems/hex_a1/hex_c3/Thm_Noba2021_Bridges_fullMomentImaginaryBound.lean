-- Prove2me | Theorems.hex_a1.hex_c3.Thm_Noba2021_Bridges_fullMomentImaginaryBound
-- name    : Noba2021.Bridges.fullMomentImaginaryBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:08:39.494562+00:00
-- url     : https://prove2.me/theorems/a1c34685-bc39-50b3-ab38-8ffcc2f8ef61
-- title:
--   Linear imaginary exponent bound under a full jump moment
-- statement:
--   Sine is bounded by the magnitude of its argument, so the pure jump imaginary component is uniformly linear.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.fullMomentImaginaryBound (μ : Measure ℝ) (h : Integrable (fun z : ℝ => |z|) μ) (γ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
      |γ*t + ∫ z, Real.sin (t*z) - (if |z| < 1 then t*z else 0) ∂μ| ≤ B* |t| := by sorry
