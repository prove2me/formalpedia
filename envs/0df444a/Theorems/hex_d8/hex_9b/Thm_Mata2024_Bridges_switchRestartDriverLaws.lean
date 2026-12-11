-- Prove2me | Theorems.hex_d8.hex_9b.Thm_Mata2024_Bridges_switchRestartDriverLaws
-- name    : Mata2024.Bridges.switchRestartDriverLaws
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:13:58.716539+00:00
-- url     : https://prove2.me/theorems/d89b8b53-8f65-5cf1-b319-a3169c83cd58
-- title:
--   Switch Restart Driver Laws
-- statement:
--   Switch Restart Driver Laws. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchRestartDriverLaws {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) :
    let H := S.driver (0,i)
    let D (ω : Ω) (a : ℕ×E) := S.driver (a.1+1,a.2) ω
    IndepFun H D (S.Pmap i) ∧
      (S.Pmap i).map H = (S.Psingle i).map (fun ω t => (S.single i).X t ω) ∧
      (S.Pmap i).map D = (S.Pmap j).map (fun ω a => S.driver a ω) := by sorry
