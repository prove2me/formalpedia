-- Prove2me | Theorems.hex_8a.hex_7f.Thm_Mata2024_Bridges_realLeftContactToNNReal
-- name    : Mata2024.Bridges.realLeftContactToNNReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:39:53.147291+00:00
-- url     : https://prove2.me/theorems/8a7f698e-5a37-53c6-b9db-77b7a96ae599
-- title:
--   RealLeftContactToNNReal
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.realLeftContactToNNReal (Y : ℝ≥0→ℝ) (s : ℝ≥0) (hs : 0<s)
    (h : Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y s))) :
    ContinuousWithinAt Y (Iio s) s := by sorry
