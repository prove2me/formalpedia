-- Prove2me | Theorems.hex_a0.hex_a0.Thm_Noba2021_Bridges_independentExponentialClockNoTie
-- name    : Noba2021.Bridges.independentExponentialClockNoTie
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:10.019209+00:00
-- url     : https://prove2.me/theorems/a0a07ea8-fa6c-5c5d-8c65-db36776cad64
-- title:
--   Independent exponential clock cannot tie a measurable time
-- statement:
--   A fixed time has zero mass under the exponential law; Tonelli then excludes all ties with an independent measurable time.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.independentExponentialClockNoTie {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) (hr : 0<r)
    (τ : Ω → ℝ) (hτ : Measurable τ) :
    (P.prod (expMeasure r)) {p : Ω × ℝ | p.2=τ p.1}=0 := by sorry
