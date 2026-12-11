-- Prove2me | Theorems.hex_4a.hex_15.Thm_Mata2024_Bridges_switchBranchSplicedCashMean
-- name    : Mata2024.Bridges.switchBranchSplicedCashMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:54.575608+00:00
-- url     : https://prove2.me/theorems/4a1581ed-032c-5882-9892-5501600db9ea
-- title:
--   Switch Branch Spliced Cash Mean
-- statement:
--   Switch Branch Spliced Cash Mean. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchBranchSplicedCashMean {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (Y : Ω→C×U) (hmY : Measurable Y) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (μ : Measure C) [SFinite μ]
    (hLaw : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map Y = μ.prod ((S.Pmap j).map Ξ))
    (O : ℝ≥0×U→E) (hmO : Measurable O)
    (hOld : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t, O (t,(Y ω).2) = S.H (S.hold 0 ω+t) ω)
    (hNew : ∀ᵐ ω ∂S.Pmap j, ∀ t,O (t,Ξ ω) = S.H t ω)
    (A : ℝ≥0→Ω→ℝ) (B : ℝ≥0×(C×U)→ℝ) (hmB : Measurable B)
    (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hB : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      B (t,Y ω) = A (S.hold 0 ω+t) ω-leftLim (fun s : ℝ => A s.toNNReal ω) (S.hold 0 ω:ℝ))
    (𝒜 : C→ℝ≥0→Ω→ℝ)
    (h𝒜 : ∀ c, ∀ᵐ ω ∂S.Pmap j, (∀ t, B (t,c,Ξ ω) = 𝒜 c t ω) ∧
      (Monotone (fun t => 𝒜 c t ω) ∧ 0 ≤ 𝒜 c 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => 𝒜 c s ω) (Ici t) t))
    (w : C→ℝ≥0∞) (hmW : Measurable w)
    (hW : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
      w (Y ω).1 = ENNReal.ofReal (Real.exp (-S.q i*(S.hold 0 ω:ℝ)))) :
    let T : Set Ω := {ω | S.state 1 ω = j}
    Measurable (fun c => switchNPV S j (𝒜 c)) ∧
    (∫⁻ ω in T,(∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
      ∂pathMeasure (fun u => A u ω)) ∂S.Pmap i)
      = (∫⁻ ω in T,(∫⁻ t in Ico (0:ℝ) (S.hold 0 ω:ℝ),
        ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun u => A u ω)) ∂S.Pmap i) +
        ∫⁻ c,w c*switchNPV S j (𝒜 c) ∂μ := by sorry
