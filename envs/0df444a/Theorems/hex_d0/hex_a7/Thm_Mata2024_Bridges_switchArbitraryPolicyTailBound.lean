-- Prove2me | Theorems.hex_d0.hex_a7.Thm_Mata2024_Bridges_switchArbitraryPolicyTailBound
-- name    : Mata2024.Bridges.switchArbitraryPolicyTailBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:54:53.145721+00:00
-- url     : https://prove2.me/theorems/d0a7de70-8e6e-59bb-b164-922ed0f5fa86
-- title:
--   Switch Arbitrary Policy Tail Bound
-- statement:
--   Switch Arbitrary Policy Tail Bound. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem Mata2024.Bridges.switchArbitraryPolicyTailBound {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i j : E) (hij : i ≠ j) (x : ℝ) (hx : 0 ≤ x)
    (π : Policy Ω) (hπ : switchAdmissible S i x π)
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmL : Measurable L) (hmR : Measurable R)
    (hFirst : ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
      π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) :
    let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
    let B : Set Ω := {ω | S.state 1 ω = j}
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let w (a : C) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    ∃ (y : C→ℝ) (a b : C→ℝ≥0∞), Measurable y ∧ Measurable a ∧ Measurable b ∧
      (∀ᵐ ω ∂S.Pmap i, ω ∈ B →
        y (H ω) = x+S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω -
          leftLim (fun s : ℝ => π.L s.toNNReal ω) (S.hold 0 ω:ℝ) +
          leftLim (fun s : ℝ => π.R s.toNNReal ω) (S.hold 0 ω:ℝ)) ∧
      (∀ᵐ h ∂μ, a h < ⊤ ∧ b h < ⊤ ∧
        (a h).toReal - β*(b h).toReal ≤ affineExtend β (V S β) (y h) j) ∧
      (∀ A : ℝ≥0→Ω→ℝ, (∀ t ω,A t ω = π.L t ω) →
        (∫⁻ ω in B,(∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => A u ω)) ∂S.Pmap i)
        = (∫⁻ ω in B,(∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
          ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun u => A u ω)) ∂S.Pmap i) + (∫⁻ h,w h*a h ∂μ)) ∧
      (∫⁻ ω in B,(∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => π.R u ω)) ∂S.Pmap i)
        = (∫⁻ ω in B,(∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
          ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun u => π.R u ω)) ∂S.Pmap i) + (∫⁻ h,w h*b h ∂μ) := by sorry
