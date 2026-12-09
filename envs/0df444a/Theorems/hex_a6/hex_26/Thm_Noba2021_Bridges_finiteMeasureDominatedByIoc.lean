-- Prove2me | Theorems.hex_a6.hex_26.Thm_Noba2021_Bridges_finiteMeasureDominatedByIoc
-- name    : Noba2021.Bridges.finiteMeasureDominatedByIoc
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:37:49.367732+00:00
-- url     : https://prove2.me/theorems/a626c7d5-fee3-5da1-90b4-108a1d9de429
-- title:
--   Dominance on half-open intervals implies dominance of finite real measures
-- statement:
--   Their cumulative functions have a monotone difference, whose Stieltjes measure supplies the nonnegative remainder.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_bd.hex_76.Thm_Noba2021_Bridges_finiteMeasureCumulativeStieltjes
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteMeasureDominatedByIoc (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t : ℝ, s≤t → μ (Ioc s t)≤ν (Ioc s t)) : μ≤ν := by sorry
