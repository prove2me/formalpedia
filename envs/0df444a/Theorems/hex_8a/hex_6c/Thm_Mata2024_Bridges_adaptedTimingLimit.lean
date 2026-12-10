-- Prove2me | Theorems.hex_8a.hex_6c.Thm_Mata2024_Bridges_adaptedTimingLimit
-- name    : Mata2024.Bridges.adaptedTimingLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:34:23.823524+00:00
-- url     : https://prove2.me/theorems/8a6c9a96-262b-5c09-a44d-0b02aa687bac
-- title:
--   Adapted Timing Limit
-- statement:
--   Adapted Timing Limit. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.adaptedTimingLimit {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
    (A : ℝ≥0→Ω→ℝ) (hA : Adapted F A)
    (u : ℕ→ℝ≥0→ℝ≥0) (hu : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 t)) :
    Adapted F (fun t ω => limUnder atTop (fun n => A (u n t) ω)) := by sorry
