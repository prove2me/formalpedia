-- Prove2me | Theorems.hex_77.hex_3e.Thm_Mata2024_Bridges_canonicalMeasurablePathVariation
-- name    : Mata2024.Bridges.canonicalMeasurablePathVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:25:20.354162+00:00
-- url     : https://prove2.me/theorems/773e9664-7657-5c5c-b6fe-ed6555197bf3
-- title:
--   Measure the variation of a raw path by dyadic grids
-- statement:
--   A countable grid functional is measurable on raw path space and equals total variation on every right-continuous path.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalMeasurablePathVariation (T : ℝ≥0) :
    ∃ V : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable V ∧
      ∀ Y : ℝ≥0 → ℝ, (∀ s, ContinuousWithinAt Y (Ici s) s) →
        V Y = eVariationOn Y (Icc 0 T) := by sorry
