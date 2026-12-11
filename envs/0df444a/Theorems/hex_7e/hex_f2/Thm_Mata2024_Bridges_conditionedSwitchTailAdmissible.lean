-- Prove2me | Theorems.hex_7e.hex_f2.Thm_Mata2024_Bridges_conditionedSwitchTailAdmissible
-- name    : Mata2024.Bridges.conditionedSwitchTailAdmissible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:26.254731+00:00
-- url     : https://prove2.me/theorems/7ef2da7d-b56a-5dd0-9872-945b1b792096
-- title:
--   Conditioned Switch Tail Admissible
-- statement:
--   Conditioned Switch Tail Admissible. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.conditionedSwitchTailAdmissible {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (β : ℝ) (hβ : 1 < β) (i j : E)
    (μ : Measure C) (Y : Ω→C×U) (hmY : Measurable Y) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hLaw : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map Y = μ.prod ((S.Pmap j).map Ξ))
    (y : C→ℝ) (ρ : C→Policy Ω)
    (hP : ∀ᵐ c ∂μ, IsPolicy (P:=S.Pmap j) (F:=S.Fmap j) (ρ c) ∧
      ∀ᵐ ω ∂S.Pmap j, ∀ t, 0 ≤ switchReserve S (y c) (ρ c) t ω)
    (w : C→ℝ≥0∞) (hw : Measurable w) (hW : ∀ c, 0 < w c)
    (R : C×U→ℝ≥0∞) (hmR : Measurable R)
    (hEq : ∀ c, IsPolicy (P:=S.Pmap j) (F:=S.Fmap j) (ρ c) →
      (∫⁻ ω,R (c,Ξ ω) ∂S.Pmap j) = switchNPV S j (ρ c).R)
    (hR : (∫⁻ ω in {ω | S.state 1 ω = j},w (Y ω).1*R (Y ω) ∂S.Pmap i) < ⊤) :
    ∀ᵐ c ∂μ, switchAdmissible S j (y c) (ρ c) ∧
      switchNPV S j (ρ c).L < ⊤ ∧ switchValue S β j (ρ c) ≤ (affineExtend β (V S β) (y c) j:EReal) := by sorry
