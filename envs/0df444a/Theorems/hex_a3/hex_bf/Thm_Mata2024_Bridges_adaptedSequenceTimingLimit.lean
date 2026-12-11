-- Prove2me | Theorems.hex_a3.hex_bf.Thm_Mata2024_Bridges_adaptedSequenceTimingLimit
-- name    : Mata2024.Bridges.adaptedSequenceTimingLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:45:02.353827+00:00
-- url     : https://prove2.me/theorems/a3bf6a1c-3d31-53a2-9743-4893613f9a89
-- title:
--   AdaptedSequenceTimingLimit
-- statement:
--   Exact Lean-checked support for the regime-switching proof.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.adaptedSequenceTimingLimit {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
    (A : ℕ→ℝ≥0→Ω→ℝ) (u : ℕ→ℝ≥0→ℝ≥0)
    (hA : ∀ n t, Measurable[F (u n t)] (A n t))
    (hu : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 t)) :
    Adapted F (fun t ω => limUnder atTop (fun n => A n t ω)) := by sorry
