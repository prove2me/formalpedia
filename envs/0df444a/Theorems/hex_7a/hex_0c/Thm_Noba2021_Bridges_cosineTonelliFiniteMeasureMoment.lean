-- Prove2me | Theorems.hex_7a.hex_0c.Thm_Noba2021_Bridges_cosineTonelliFiniteMeasureMoment
-- name    : Noba2021.Bridges.cosineTonelliFiniteMeasureMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:56:48.636434+00:00
-- url     : https://prove2.me/theorems/7a0c2f4d-df7e-5387-9ce7-77362ec39319
-- title:
--   Cosine criterion for the first absolute probability moment
-- statement:
--   A finite measure has finite first absolute moment exactly when its truncated cosine deficit integral is finite.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_b0.hex_6b.Thm_Noba2021_Bridges_cosineTonelliImpliesLargeMoment
import Theorems.hex_c8.hex_9d.Thm_Noba2021_Bridges_cosineMomentUpper
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineTonelliFiniteMeasureMoment (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun z : ℝ => |z|) μ ↔
      (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) < ⊤ := by sorry
