-- Prove2me | Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
-- name    : Mata2024.Bridges.exponentialRealSurvival
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:13:27.412119+00:00
-- url     : https://prove2.me/theorems/a01739f3-c341-55bc-88b2-15bc87709e57
-- title:
--   Exponential Real Survival
-- statement:
--   Exponential Real Survival. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.exponentialRealSurvival (r : ℝ) (hr : 0 < r) :
    (∀ t ≥ 0, expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-r*t))) ∧
      (∀ᵐ t ∂expMeasure r, 0 < t) := by sorry
