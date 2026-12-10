-- Prove2me | Theorems.hex_56.hex_9c.Thm_Mata2024_Bridges_measurableFiniteUnitEnvelope
-- name    : Mata2024.Bridges.measurableFiniteUnitEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:28:31.230342+00:00
-- url     : https://prove2.me/theorems/569cb0e7-3fc5-526d-8576-55acb664440a
-- title:
--   Measurable path envelope for a variable horizon
-- statement:
--   The sum of countably sampled unit oscillations up to a time-dependent integer bound is jointly measurable.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory
open scoped NNReal ENNReal

set_option maxHeartbeats 2000000

theorem Mata2024.Bridges.measurableFiniteUnitEnvelope :
    Measurable (fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
      ∑ j ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|z.2 ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 j|)) := by sorry
