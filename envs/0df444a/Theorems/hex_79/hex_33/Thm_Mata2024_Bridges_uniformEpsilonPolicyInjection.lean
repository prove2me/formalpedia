-- Prove2me | Theorems.hex_79.hex_33.Thm_Mata2024_Bridges_uniformEpsilonPolicyInjection
-- name    : Mata2024.Bridges.uniformEpsilonPolicyInjection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:26.537467+00:00
-- url     : https://prove2.me/theorems/79338b58-b423-5da9-b1ab-8d60e7a9cbf3
-- title:
--   Uniform Epsilon Policy Injection
-- statement:
--   Uniform Epsilon Policy Injection. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.uniformEpsilonPolicyInjection {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 0, ∀ π : Policy Ω, switchAdmissible S i x π →
      ((V S β x i-ε:ℝ):EReal) ≤ switchValue S β i π →
      switchNPV S i π.R ≤ ENNReal.ofReal C := by sorry
