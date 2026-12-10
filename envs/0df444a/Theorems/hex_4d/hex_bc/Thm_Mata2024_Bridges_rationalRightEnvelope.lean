-- Prove2me | Theorems.hex_4d.hex_bc.Thm_Mata2024_Bridges_rationalRightEnvelope
-- name    : Mata2024.Bridges.rationalRightEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:28:17.937188+00:00
-- url     : https://prove2.me/theorems/4dbc79dc-06bb-548b-8a8a-ced492123339
-- title:
--   Countable envelope for a right-continuous path
-- statement:
--   The absolute level before a deterministic horizon is bounded by the supremum over rational times clipped at the horizon.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rationalRightEnvelope (Y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hrω : ∀ t, ContinuousWithinAt Y (Ici t) t) (s : ℝ≥0) (hs : s ≤ T) :
    ENNReal.ofReal (|Y s|) ≤ ⨆ q : ℚ, ENNReal.ofReal (|Y (min T (Real.toNNReal (q : ℝ)))|) := by sorry
