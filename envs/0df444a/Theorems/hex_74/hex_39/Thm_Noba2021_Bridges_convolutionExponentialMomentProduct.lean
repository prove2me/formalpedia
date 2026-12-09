-- Prove2me | Theorems.hex_74.hex_39.Thm_Noba2021_Bridges_convolutionExponentialMomentProduct
-- name    : Noba2021.Bridges.convolutionExponentialMomentProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:56.832371+00:00
-- url     : https://prove2.me/theorems/7439d609-7ae2-5217-9deb-b5b42287da1e
-- title:
--   Exponential moment of a convolution is the product of the moments
-- statement:
--   Use nonnegative Tonelli, so the identity works also for an infinite exponential moment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.convolutionExponentialMomentProduct (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (θ : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂(μ ∗ ν)) =
      (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂μ)*
      (∫⁻ z, ENNReal.ofReal (Real.exp (θ*z)) ∂ν) := by sorry
