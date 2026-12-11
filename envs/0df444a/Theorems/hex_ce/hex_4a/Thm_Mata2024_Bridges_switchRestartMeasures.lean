-- Prove2me | Theorems.hex_ce.hex_4a.Thm_Mata2024_Bridges_switchRestartMeasures
-- name    : Mata2024.Bridges.switchRestartMeasures
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.589154+00:00
-- url     : https://prove2.me/theorems/ce4ad362-84e4-548c-a7c7-ec4f3cdc9349
-- title:
--   Switch Restart Measures
-- statement:
--   Switch Restart Measures. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchRestartMeasures {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let P (n : ℕ) (ω : Ω) : U :=
      (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
        fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ (j : E) := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let H (j : E) (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    (∀ n, Measurable (P n)) ∧ (∀ j, Measurable (H j)) ∧
      ∀ j, i ≠ j → ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map (fun ω => (H j ω,P 1 ω))
        = (μ j).prod ((S.Pmap j).map (P 0)) := by sorry
