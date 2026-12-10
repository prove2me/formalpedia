-- Prove2me | Theorems.hex_a4.hex_5a.Thm_Mata2024_Bridges_deterministicShiftPastIndependent
-- name    : Mata2024.Bridges.deterministicShiftPastIndependent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:20:56.941526+00:00
-- url     : https://prove2.me/theorems/a45a126c-3902-5d5e-8754-75da5e98c9e9
-- title:
--   Deterministic Shift Past Independent
-- statement:
--   Deterministic Shift Past Independent. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology ProbabilityTheory
set_option autoImplicit false

theorem Mata2024.Bridges.deterministicShiftPastIndependent {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (s : ℝ≥0)
    (A : Ω→ℝ) (hA : Measurable[F s] A) :
    A ⟂ᵢ[P] (fun ω (u : ℝ≥0) => M.X (s+u) ω-M.X s ω) := by sorry
