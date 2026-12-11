-- Prove2me | Theorems.hex_b7.hex_a3.Thm_Mata2024_Bridges_strictDyadicUpperWindow
-- name    : Mata2024.Bridges.strictDyadicUpperWindow
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:17.737664+00:00
-- url     : https://prove2.me/theorems/b7a30165-0f40-588b-bc2d-17ab20ed8f24
-- title:
--   Strict Dyadic Upper Window
-- statement:
--   Strict Dyadic Upper Window. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.strictDyadicUpperWindow (n : ℕ) (s : ℝ≥0) :
    let k := Nat.ceil ((s:ℝ)*(2:ℝ)^n)+1
    (k:ℝ≥0)/(2:ℝ≥0)^n ≤ s+2/(2:ℝ≥0)^n := by sorry
