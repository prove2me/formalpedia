-- Prove2me | Theorems.hex_a2.hex_ce.Thm_Mata2024_Bridges_exponentialSurvivalOccupation
-- name    : Mata2024.Bridges.exponentialSurvivalOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:32:45.249284+00:00
-- url     : https://prove2.me/theorems/a2ce57f0-1151-5c36-9484-dbb3d1906c6e
-- title:
--   Exponential Survival Occupation
-- statement:
--   Exponential Survival Occupation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.exponentialSurvivalOccupation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω→ℝ≥0∞) (hmT : Measurable T) (α rate : ℝ) (hα : 0 < α) (hRate : 0 ≤ rate)
    (hT : ∀ t : ℝ≥0, P {ω | (t:ℝ≥0∞)<T ω} = ENNReal.ofReal (Real.exp (-((t:ℝ)*rate)))) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (t.toNNReal:ℝ≥0∞)<T ω then Real.exp (-α*t) else 0 ∂volume ∂P) = 1/(α+rate) := by sorry
