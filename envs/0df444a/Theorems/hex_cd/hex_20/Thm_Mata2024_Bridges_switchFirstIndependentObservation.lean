-- Prove2me | Theorems.hex_cd.hex_20.Thm_Mata2024_Bridges_switchFirstIndependentObservation
-- name    : Mata2024.Bridges.switchFirstIndependentObservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:25.660236+00:00
-- url     : https://prove2.me/theorems/cd208521-8d53-541c-9a7c-06e6f468da32
-- title:
--   Switch First Independent Observation
-- statement:
--   Switch First Independent Observation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstIndependentObservation {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    IndepFun (S.hold 0) (S.driver (0,i)) (S.Pmap i) ∧
      ∀ t : ℝ≥0, S.Pmap i {ω | t < S.hold 0 ω} =
        ENNReal.ofReal (Real.exp (-exitRate S i*(t:ℝ))) := by sorry
