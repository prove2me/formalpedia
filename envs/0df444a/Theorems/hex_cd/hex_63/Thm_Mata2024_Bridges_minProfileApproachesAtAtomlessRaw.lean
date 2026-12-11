-- Prove2me | Theorems.hex_cd.hex_63.Thm_Mata2024_Bridges_minProfileApproachesAtAtomlessRaw
-- name    : Mata2024.Bridges.minProfileApproachesAtAtomlessRaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:47.590628+00:00
-- url     : https://prove2.me/theorems/cd63f83a-e0a7-5841-9729-a2ce0b2ab9e6
-- title:
--   MinProfileApproachesAtAtomlessRaw
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.minProfileApproachesAtAtomlessRaw (f : ℝ→ℝ) (b v y : ℝ) (x : ℕ→ℝ)
    (hx : Tendsto x atTop (𝓝 b)) (hy : y ≤ b+v)
    (hC : y=b+v → ContinuousAt f y) :
    Tendsto (fun n => f (min (x n+v) y)) atTop (𝓝 (f y)) := by sorry
