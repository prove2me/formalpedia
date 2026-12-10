-- Prove2me | Theorems.hex_69.hex_60.Thm_Mata2024_Bridges_gDecomposition
-- name    : Mata2024.Bridges.gDecomposition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:21.518976+00:00
-- url     : https://prove2.me/theorems/6960ffea-9852-503e-b248-30840ff65370
-- title:
--   Candidate slope split into exit discount and terminal occupation
-- statement:
--   Linearity of the actual killed occupation gives the candidate slope as beta times the exit transform plus the discounted occupation of the right payoff slope.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.gDecomposition {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (θ r β b : ℝ) (hθ : 0 < θ) (hr : 0 < r)
    (hb : 0 ≤ b) (w : ℝ → ℝ) (hw : Payoff w θ r β) :
    g M θ r β w b = β*nu M θ b + r*Hres M θ b (rightSlope w) b := by sorry
