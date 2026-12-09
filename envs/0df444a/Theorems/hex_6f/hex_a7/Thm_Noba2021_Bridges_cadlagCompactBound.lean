-- Prove2me | Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
-- name    : Noba2021.Bridges.cadlagCompactBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:48:49.648883+00:00
-- url     : https://prove2.me/theorems/6fa72101-0b2f-506b-a517-fee2d3f502df
-- title:
--   Càdlàg paths are bounded on compact intervals
-- statement:
--   Use finite local bounds from right continuity and finite left limits.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Bornology
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cadlagCompactBound (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ T, |f t| ≤ B := by sorry
