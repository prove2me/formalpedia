-- Prove2me | Theorems.hex_61.hex_68.Thm_Noba2018_Periodic_Bridges_independent_exp_clock_avoids_path_time
-- name    : Noba2018.Periodic.Bridges.independent_exp_clock_avoids_path_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:42:15.960438+00:00
-- url     : https://prove2.me/theorems/6168fd7d-bd03-50d8-b8c7-d9cf74b64767
-- title:
--   Independent exponential observations avoid an exact path time
-- statement:
--   Independent exponential observations avoid an exact path time.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.independent_exp_clock_avoids_path_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : ℝ) (hr : 0 < r)
    (T : Ω → ℝ) (U : Ω → ℝ≥0∞)
    (hT : HasLaw T (expMeasure r) P) (hU : Measurable U)
    (hInd : IndepFun T U P) :
    ∀ᵐ w ∂P, (ENNReal.ofReal (T w)) ≠ U w := by sorry
