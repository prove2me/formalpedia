-- Prove2me | Theorems.hex_4a.hex_a0.Thm_Mata2024_Bridges_switchBarrierNegativeAffine
-- name    : Mata2024.Bridges.switchBarrierNegativeAffine
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.393973+00:00
-- url     : https://prove2.me/theorems/4aa01a68-6783-5bb8-9313-a7bf0d3aaeea
-- title:
--   Affine extension of the switching barrier value to negative reserves
-- statement:
--   Affine extension of the switching barrier value to negative reserves. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierNegativeAffine {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i : E) (x : ℝ) (hx : x ≤ 0) :
    Vb S β b x i = β*x+Vb S β b 0 i := by sorry
