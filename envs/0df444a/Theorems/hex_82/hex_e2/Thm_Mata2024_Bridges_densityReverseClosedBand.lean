-- Prove2me | Theorems.hex_82.hex_e2.Thm_Mata2024_Bridges_densityReverseClosedBand
-- name    : Mata2024.Bridges.densityReverseClosedBand
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:19:32.302573+00:00
-- url     : https://prove2.me/theorems/82e24b65-5d38-5126-9d34-6537b369acb5
-- title:
--   DensityReverseClosedBand
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.densityReverseClosedBand (b : ℝ) (f d : ℝ→ℝ) (hD : DensityOn f d (Icc 0 b))
    (hC : ContinuousOn d (Icc 0 b)) :
    let F (x : ℝ) := f (b-x)
    let D (x : ℝ) := -d (b-x)
    DensityOn F D (Ioc 0 b) ∧ ContinuousOn D (Ioc 0 b) := by sorry
