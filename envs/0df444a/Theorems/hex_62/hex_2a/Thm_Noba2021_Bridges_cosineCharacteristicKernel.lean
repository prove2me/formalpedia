-- Prove2me | Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
-- name    : Noba2021.Bridges.cosineCharacteristicKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:45:46.045975+00:00
-- url     : https://prove2.me/theorems/622aae93-02f5-5cdf-afba-0367d5e8dd4c
-- title:
--   Characteristic function represents the cosine kernel
-- statement:
--   For a real probability law, the inner cosine deficit kernel integral equals the real part deficit of its characteristic function divided by frequency squared.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineCharacteristicKernel (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) =
      ENNReal.ofReal ((1-(charFun μ t).re)/t^2) := by sorry
