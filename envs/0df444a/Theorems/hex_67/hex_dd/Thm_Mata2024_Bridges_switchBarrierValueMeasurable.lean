-- Prove2me | Theorems.hex_67.hex_dd.Thm_Mata2024_Bridges_switchBarrierValueMeasurable
-- name    : Mata2024.Bridges.switchBarrierValueMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.521682+00:00
-- url     : https://prove2.me/theorems/67dd9e71-5c4d-54d0-928f-8f370f62d532
-- title:
--   Switch Barrier Value Measurable
-- statement:
--   Switch Barrier Value Measurable. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierValueMeasurable {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i : E) :
    LipschitzWith (1+β).toNNReal (fun x => Vb S β b x i) := by sorry
