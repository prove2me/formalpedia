-- Prove2me | Theorems.hex_ac.hex_fe.Thm_Mata2024_Bridges_switchArbitraryPolicyLowerApprox
-- name    : Mata2024.Bridges.switchArbitraryPolicyLowerApprox
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:37:38.444119+00:00
-- url     : https://prove2.me/theorems/acfe296a-4240-51c1-8837-f3539cc36fe8
-- title:
--   Switch Arbitrary Policy Lower Approx
-- statement:
--   Switch Arbitrary Policy Lower Approx. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem Mata2024.Bridges.switchArbitraryPolicyLowerApprox {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (x : ℝ) (hx : 0 ≤ x) (ρ : Policy Ω)
    (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ)
    (ε : ℝ) (hε : 0 < ε) :
    terminalValue (S.single i) (S.q i) (exitRate S i) β x
      (fun u => hat S β (V S β) u i) ρ ≤ switchOpt S β x i + (ε:EReal) := by sorry
