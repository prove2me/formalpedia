-- Prove2me | Theorems.hex_9e.hex_66.Thm_Renaud2019_Parisian_Bridges_translateDensityWindow
-- name    : Renaud2019.Parisian.Bridges.translateDensityWindow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:22.6604+00:00
-- url     : https://prove2.me/theorems/9e66822e-09af-5e93-8cee-1eec45d25d22
-- title:
--   Translate the positive reserve integration window
-- statement:
--   Translate Lebesgue measure and use the indicator of nonnegative reserves to identify the new window.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set
open scoped ENNReal

theorem Renaud2019.Parisian.Bridges.translateDensityWindow (a d : ℝ) (hd : 0 ≤ d)
    (g : ℝ → ℝ≥0∞) :
    (∫⁻ y in Icc (0:ℝ) (a+d), (if 0 ≤ y-d then g (y-d) else 0)) =
    ∫⁻ y in Icc (0:ℝ) a, g y := by sorry
