-- Prove2me | Theorems.hex_51.hex_58.Thm_Mata2024_Bridges_switchFirstHoldLaw
-- name    : Mata2024.Bridges.switchFirstHoldLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:09:28.048685+00:00
-- url     : https://prove2.me/theorems/51588aed-c0a8-5c46-8bb4-4375a34de4d4
-- title:
--   First holding-time survival and next-regime law
-- statement:
--   The first holding-time and destination survival probability follows from the model with the trivial initial history.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstHoldLaw {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) (hij : i ≠ j) :
    (∀ t : ℝ≥0, S.Pmap i {ω | S.state 1 ω = j ∧ t < S.hold 0 ω} =
      ENNReal.ofReal (S.rate i j / exitRate S i * Real.exp (-exitRate S i*(t:ℝ)))) ∧
    S.Pmap i {ω | S.state 1 ω = j} = ENNReal.ofReal (S.rate i j / exitRate S i) := by sorry
