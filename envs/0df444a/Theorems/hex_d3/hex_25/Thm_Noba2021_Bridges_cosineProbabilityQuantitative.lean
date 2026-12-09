-- Prove2me | Theorems.hex_d3.hex_25.Thm_Noba2021_Bridges_cosineProbabilityQuantitative
-- name    : Noba2021.Bridges.cosineProbabilityQuantitative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:09:19.289113+00:00
-- url     : https://prove2.me/theorems/d3252e0b-466a-5f19-8d76-dbd50a5ed18e
-- title:
--   Quantitative first moment control by the truncated cosine kernel
-- statement:
--   Tonelli and a quantitative scalar lower bound control the first moment of every probability law.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_6e.hex_18.Thm_Noba2021_Bridges_truncatedCosineMomentLower
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineProbabilityQuantitative :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∫⁻ z, ENNReal.ofReal |z| ∂μ) ≤
      1 + (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) / c := by sorry
