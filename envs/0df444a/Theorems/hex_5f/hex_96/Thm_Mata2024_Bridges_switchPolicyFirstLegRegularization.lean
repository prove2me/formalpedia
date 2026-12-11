-- Prove2me | Theorems.hex_5f.hex_96.Thm_Mata2024_Bridges_switchPolicyFirstLegRegularization
-- name    : Mata2024.Bridges.switchPolicyFirstLegRegularization
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:59.126013+00:00
-- url     : https://prove2.me/theorems/5f96671e-0693-50ce-8fd0-62ac9a8ce535
-- title:
--   Switch Policy First Leg Regularization
-- statement:
--   Switch Policy First Leg Regularization. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchPolicyFirstLegRegularization {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (π : Policy Ω) (hp : switchAdmissible S i x π) :
    ∃ L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable L ∧ Measurable R ∧
      let X (ω : Ω) (s : ℝ≥0) := (S.single i).X s ω
      let ρ : Policy Ω := ⟨fun t ω => L (t,X ω),fun t ω => R (t,X ω)⟩
      IsPolicy (P:=S.Psingle i) (F:=S.Fsingle i) ρ ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ t, 0 ≤ reserve (S.single i) x ρ t ω) ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
        π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) := by sorry
