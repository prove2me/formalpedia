-- Prove2me | Theorems.hex_8c.hex_25.Thm_Mata2024_Bridges_exponentialLinearMoment
-- name    : Mata2024.Bridges.exponentialLinearMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:28:41.542954+00:00
-- url     : https://prove2.me/theorems/8c25452d-1074-5181-9180-97f91bca3ccd
-- title:
--   First moment of the exponential holding law
-- statement:
--   The expectation of one plus the nonnegative holding time of rate r is one plus the reciprocal of r.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.exponentialLinearMoment (r : ℝ) (hr : 0 < r) :
    (∫⁻ t : ℝ, 1 + ENNReal.ofReal t ∂expMeasure r) = 1+ENNReal.ofReal r⁻¹ := by sorry
