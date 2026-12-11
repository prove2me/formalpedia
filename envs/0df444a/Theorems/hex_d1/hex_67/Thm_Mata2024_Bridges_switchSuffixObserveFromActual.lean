-- Prove2me | Theorems.hex_d1.hex_67.Thm_Mata2024_Bridges_switchSuffixObserveFromActual
-- name    : Mata2024.Bridges.switchSuffixObserveFromActual
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:54:53.752254+00:00
-- url     : https://prove2.me/theorems/d167594d-995a-57e6-bd9e-34b75d8c2bcb
-- title:
--   Switch Suffix Observe From Actual
-- statement:
--   Switch Suffix Observe From Actual. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchSuffixObserveFromActual {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let P (n : ℕ) (ω : Ω) : U :=
      (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
        fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
    ∃ V : ℝ≥0×U→ℝ×E, Measurable V ∧
      (∀ᵐ ω ∂S.Pmap j, ∀ t, V (t,P 0 ω) = (S.X t ω,S.H t ω)) ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        V (t,P 1 ω) = (S.X (S.hold 0 ω+t) ω - S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω)) ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        ContinuousWithinAt (fun s => (V (s,P 1 ω)).1) (Ici t) t) := by sorry
