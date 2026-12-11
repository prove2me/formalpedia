-- Prove2me | Theorems.hex_96.hex_8f.Thm_Mata2024_Bridges_switchPolicyFirstLegSections
-- name    : Mata2024.Bridges.switchPolicyFirstLegSections
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.804408+00:00
-- url     : https://prove2.me/theorems/968f5b52-f427-5028-8977-7f38282150fa
-- title:
--   Switch Policy First Leg Sections
-- statement:
--   Switch Policy First Leg Sections. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchPolicyFirstLegSections {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A : ℝ≥0→Ω→ℝ) (hA : Adapted (S.Fmap i) A) :
    ∃ B : ℝ≥0→(ℝ≥0→ℝ)→ℝ, (∀ t, Measurable (B t)) ∧
      Adapted (S.Fsingle i) (fun t ω => B t (fun s => (S.single i).X s ω)) ∧
      ∀ t, ∀ᵐ ω ∂S.Pmap i, t < S.hold 0 ω → A t ω = B t (S.driver (0,i) ω) := by sorry
