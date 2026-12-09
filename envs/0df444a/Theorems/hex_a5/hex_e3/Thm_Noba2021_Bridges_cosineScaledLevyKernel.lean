-- Prove2me | Theorems.hex_a5.hex_e3.Thm_Noba2021_Bridges_cosineScaledLevyKernel
-- name    : Noba2021.Bridges.cosineScaledLevyKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:08:53.904638+00:00
-- url     : https://prove2.me/theorems/a5e371ee-667e-597c-9aab-0b505a2af0d2
-- title:
--   Upper cosine bound for a scaled Lévy kernel
-- statement:
--   The explicit scaling cancels in the first-moment upper bound after changing the order of integration.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_c8.hex_9d.Thm_Noba2021_Bridges_cosineMomentUpper
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineScaledLevyKernel (μ : Measure ℝ) [SFinite μ] (r : ℝ) (hr : 0 < r) :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z,
      ENNReal.ofReal (r * ((1-Real.cos (t*(z/r)))/t^2)) ∂μ) ≤
      ENNReal.ofReal (5/2) * (∫⁻ z, ENNReal.ofReal |z| ∂μ) := by sorry
