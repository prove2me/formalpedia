-- Prove2me | Theorems.hex_5d.hex_e8.Thm_Mata2024_Bridges_rawSwitchTailCashRepresentation
-- name    : Mata2024.Bridges.rawSwitchTailCashRepresentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:19.552999+00:00
-- url     : https://prove2.me/theorems/5de851e7-0f15-5d49-9c14-b56e1a3faad0
-- title:
--   Raw Switch Tail Cash Representation
-- statement:
--   Raw Switch Tail Cash Representation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.rawSwitchTailCashRepresentation {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (Y : Ω→C×U) (Ξ : Ω→U)
    (O : ℝ≥0×U→E) (hmO : Measurable O)
    (hOld : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      O (t,(Y ω).2) = S.H (S.hold 0 ω+t) ω)
    (hNew : ∀ᵐ ω ∂S.Pmap j, ∀ t,O (t,Ξ ω) = S.H t ω)
    (A : ℝ≥0→Ω→ℝ) (B : ℝ≥0×(C×U)→ℝ) (hmB : Measurable B)
    (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hB : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      B (t,Y ω) = A (S.hold 0 ω+t) ω-leftLim (fun s : ℝ => A s.toNNReal ω) (S.hold 0 ω:ℝ)) :
    ∃ G : C×U→ℝ≥0∞, Measurable G ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
        let D (t : ℝ) := ENNReal.ofReal (discount S t.toNNReal ω)
        let T := S.hold 0 ω
        (∫⁻ t,D t ∂pathMeasure (fun t => A t ω)) =
          (∫⁻ t in Ico (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-S.q i*t)) ∂pathMeasure (fun t => A t ω)) +
            ENNReal.ofReal (Real.exp (-S.q i*(T:ℝ)))*G (Y ω)) ∧
      (∀ c : C,
        (∀ᵐ ω ∂S.Pmap j, Monotone (fun t => B (t,c,Ξ ω)) ∧ 0 ≤ B (0,c,Ξ ω) ∧
          ∀ t, ContinuousWithinAt (fun s => B (s,c,Ξ ω)) (Ici t) t) →
        (∫⁻ ω,G (c,Ξ ω) ∂S.Pmap j) = switchNPV S j (fun t ω => B (t,c,Ξ ω))) := by sorry
