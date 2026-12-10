-- Prove2me | Theorems.hex_80.hex_fa.Thm_Mata2024_Bridges_scaledExponentialFromTails
-- name    : Mata2024.Bridges.scaledExponentialFromTails
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:09:19.42231+00:00
-- url     : https://prove2.me/theorems/80fa749a-1d59-5363-8b4b-01722ae71b14
-- title:
--   Finite-measure identification by exponential tails
-- statement:
--   Half-line probabilities determine the scaled exponential law, including a zero-mass case.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.scaledExponentialFromTails (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) (hr : 0 < r)
    (h : ∀ t ≥ 0, μ (Ioi t) = μ univ*ENNReal.ofReal (Real.exp (-r*t))) :
    μ = (μ univ) • expMeasure r := by sorry
