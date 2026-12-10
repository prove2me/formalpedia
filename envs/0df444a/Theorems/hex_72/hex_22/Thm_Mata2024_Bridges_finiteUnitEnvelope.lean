-- Prove2me | Theorems.hex_72.hex_22.Thm_Mata2024_Bridges_finiteUnitEnvelope
-- name    : Mata2024.Bridges.finiteUnitEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:43:14.899093+00:00
-- url     : https://prove2.me/theorems/72225ca3-9fd1-578c-98e8-9a565c0556ee
-- title:
--   Path envelope from unit intervals
-- statement:
--   The absolute level below a time horizon is bounded by the sum of countably sampled unit oscillations.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteUnitEnvelope (Y : ℝ≥0 → ℝ) (h0 : Y 0 = 0)
    (hr : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (T t : ℝ≥0) (ht : t ≤ T) :
    ENNReal.ofReal (|Y t|) ≤ ∑ j ∈ Finset.range (⌊(T : ℝ)⌋₊+1),
      ⨆ r : ℚ, ENNReal.ofReal (|Y ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-Y j|) := by sorry
