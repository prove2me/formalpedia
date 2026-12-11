-- Prove2me | Theorems.hex_80.hex_3e.Thm_Mata2024_Bridges_switchArbitrarySettlement
-- name    : Mata2024.Bridges.switchArbitrarySettlement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.97503+00:00
-- url     : https://prove2.me/theorems/803ec8c4-825d-5684-b709-e00694e32e8e
-- title:
--   Switch Arbitrary Settlement
-- statement:
--   Switch Arbitrary Settlement. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchArbitrarySettlement {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (x : ℝ)
    (π : Policy Ω) (hπ : switchAdmissible S i x π)
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmL : Measurable L) (hmR : Measurable R)
    (hFirst : ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
      π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω))
    (ρ : Policy Ω) (hρ : Admissible (S.single i) (S.q i+exitRate S i) x ρ)
    (hOne : ∀ᵐ ω ∂S.Psingle i, ∀ t,
      ρ.L t ω = L (t,fun s => (S.single i).X s ω) ∧ ρ.R t ω = R (t,fun s => (S.single i).X s ω)) :
    ∃ B : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable B ∧
      (∀ᵐ ω ∂S.Psingle i, ∀ T > (0:ℝ≥0),
        B (T,fun t => (S.single i).X t ω) =
          x+(S.single i).X T ω-leftLim (fun s : ℝ => ρ.L s.toNNReal ω) (T:ℝ)+
          leftLim (fun s : ℝ => ρ.R s.toNNReal ω) (T:ℝ)) ∧
      ∀ j, i ≠ j →
        let D := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
        let T := (expMeasure (exitRate S i)).map Real.toNNReal
        let μ := (ENNReal.ofReal (S.rate i j / exitRate S i) • T).prod (D.prod (S.jumpLaw i j))
        let H (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
        ∀ (y : ℝ≥0×(ℝ≥0→ℝ)×ℝ→ℝ), Measurable y →
          (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
            y (H ω) = x+S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω -
              leftLim (fun s : ℝ => π.L s.toNNReal ω) (S.hold 0 ω:ℝ) +
              leftLim (fun s : ℝ => π.R s.toNNReal ω) (S.hold 0 ω:ℝ)) →
          ∀ᵐ a ∂μ, y a = B (a.1,a.2.1)+a.2.2 := by sorry
