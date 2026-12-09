-- Prove2me | Theorems.hex_89.hex_67.Thm_Noba2021_Bridges_nNRealPoissonRectangleIntensity
-- name    : Noba2021.Bridges.nNRealPoissonRectangleIntensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:27.842754+00:00
-- url     : https://prove2.me/theorems/89676c12-c8ad-58f6-97b8-2a5ed2caf321
-- title:
--   Intensity of a finite Poisson rectangle in nonnegative time
-- statement:
--   Compute the time-strip intensity as the nonnegative interval length times mark intensity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.nNRealPoissonRectangleIntensity (ν : Measure ℝ) [IsFiniteMeasure ν] (s t : ℝ≥0)
    (B : Set ℝ) (hB : MeasurableSet B) :
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))
    (τ.prod ν) (Ioc s t ×ˢ B) = (↑(t-s) : ℝ≥0∞)*ν B := by sorry
