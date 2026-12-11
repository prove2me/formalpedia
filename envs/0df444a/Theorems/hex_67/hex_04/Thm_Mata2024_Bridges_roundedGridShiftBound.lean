-- Prove2me | Theorems.hex_67.hex_04.Thm_Mata2024_Bridges_roundedGridShiftBound
-- name    : Mata2024.Bridges.roundedGridShiftBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:16.994073+00:00
-- url     : https://prove2.me/theorems/670461fa-851f-5a1f-b702-17f31fb5838d
-- title:
--   Rounded Grid Shift Bound
-- statement:
--   Rounded Grid Shift Bound. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.roundedGridShiftBound (δ : ℝ) (hd : 0 < δ) (x : ℝ) :
    let k := Nat.ceil (max x 0/δ)
    let z := (k:ℝ)*δ
    x ≤ z ∧ z-x ≤ δ+|x| := by sorry
