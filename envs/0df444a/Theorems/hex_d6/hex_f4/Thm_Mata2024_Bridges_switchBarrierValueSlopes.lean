-- Prove2me | Theorems.hex_d6.hex_f4.Thm_Mata2024_Bridges_switchBarrierValueSlopes
-- name    : Mata2024.Bridges.switchBarrierValueSlopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:36:32.136295+00:00
-- url     : https://prove2.me/theorems/d6f48d91-ce11-5bb8-bb80-55254c8c5606
-- title:
--   Global Lipschitz bounds for a fixed switching barrier value
-- statement:
--   Global Lipschitz bounds for a fixed switching barrier value. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierValueSlopes {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i : E) (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ Vb S β b y i-Vb S β b x i ∧ Vb S β b y i-Vb S β b x i ≤ (1+β)*(y-x) := by sorry
