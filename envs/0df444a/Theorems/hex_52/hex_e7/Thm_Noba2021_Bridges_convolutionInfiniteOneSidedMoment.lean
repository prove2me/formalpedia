-- Prove2me | Theorems.hex_52.hex_e7.Thm_Noba2021_Bridges_convolutionInfiniteOneSidedMoment
-- name    : Noba2021.Bridges.convolutionInfiniteOneSidedMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:30:33.35437+00:00
-- url     : https://prove2.me/theorems/52e71a75-e674-5ef8-a203-97bea3e75e41
-- title:
--   Infinite one-sided moment survives independent addition
-- statement:
--   Every fixed translation preserves an infinite one-sided moment, and Tonelli transfers this to convolution.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory
set_option autoImplicit false

theorem Noba2021.Bridges.convolutionInfiniteOneSidedMoment (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : ℝ) (h : (∫⁻ z, ENNReal.ofReal (s*z) ∂μ) = ⊤) :
    (∫⁻ z, ENNReal.ofReal (s*z) ∂(μ ∗ ν)) = ⊤ := by sorry
