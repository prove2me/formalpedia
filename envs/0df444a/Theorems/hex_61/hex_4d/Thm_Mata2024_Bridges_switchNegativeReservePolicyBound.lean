-- Prove2me | Theorems.hex_61.hex_4d.Thm_Mata2024_Bridges_switchNegativeReservePolicyBound
-- name    : Mata2024.Bridges.switchNegativeReservePolicyBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:25.637764+00:00
-- url     : https://prove2.me/theorems/614d6b06-cd16-5451-83e3-5ab2710c161c
-- title:
--   Switch Negative Reserve Policy Bound
-- statement:
--   Switch Negative Reserve Policy Bound. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchNegativeReservePolicyBound {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (x : ℝ) (π : Policy Ω) (hπ : switchAdmissible S i x π) :
    switchNPV S i π.L < ⊤ ∧ switchValue S β i π ≤ (affineExtend β (V S β) x i : EReal) := by sorry
