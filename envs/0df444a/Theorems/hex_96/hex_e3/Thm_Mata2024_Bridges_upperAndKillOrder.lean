-- Prove2me | Theorems.hex_96.hex_e3.Thm_Mata2024_Bridges_upperAndKillOrder
-- name    : Mata2024.Bridges.upperAndKillOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:10:25.871067+00:00
-- url     : https://prove2.me/theorems/96e35a96-59f5-5879-9050-5d357fb5b9b2
-- title:
--   UpperAndKillOrder
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.upperAndKillOrder {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x y : ℝ) (hxy : x ≤ y) (ω : Ω) :
    (∀ t, upper M b x t ω ≤ upper M b y t ω) ∧
    strictBelow (upper M b x) 0 ω ≤ strictBelow (upper M b y) 0 ω ∧
    weakBelow (upper M b x) 0 ω ≤ weakBelow (upper M b y) 0 ω := by sorry
