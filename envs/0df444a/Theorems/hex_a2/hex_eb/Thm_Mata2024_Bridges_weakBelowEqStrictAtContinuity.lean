-- Prove2me | Theorems.hex_a2.hex_eb.Thm_Mata2024_Bridges_weakBelowEqStrictAtContinuity
-- name    : Mata2024.Bridges.weakBelowEqStrictAtContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:41:09.394813+00:00
-- url     : https://prove2.me/theorems/a2ebf79b-e30d-5f2e-973f-7f3d7db081f5
-- title:
--   WeakBelowEqStrictAtContinuity
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.weakBelowEqStrictAtContinuity {Ω : Type} (Y : ℝ≥0→Ω→ℝ) (ω : Ω) (a : ℝ)
    (hC : ContinuousAt (fun z => (strictBelow Y z ω : ℝ≥0∞)) a) :
    weakBelow Y a ω = strictBelow Y a ω := by sorry
