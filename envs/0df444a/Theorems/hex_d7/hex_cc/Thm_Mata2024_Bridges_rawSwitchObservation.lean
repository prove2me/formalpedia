-- Prove2me | Theorems.hex_d7.hex_cc.Thm_Mata2024_Bridges_rawSwitchObservation
-- name    : Mata2024.Bridges.rawSwitchObservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:28.425377+00:00
-- url     : https://prove2.me/theorems/d7cc315a-833d-5083-9177-8f669aedcaf4
-- title:
--   Raw Switch Observation
-- statement:
--   Raw Switch Observation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.rawSwitchObservation {E : Type} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (hE : ∀ A : Set E, MeasurableSet A) (i : E) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (p : U) (n : ℕ) := p.2.1 (n,state p n)
    let mark (p : U) (n : ℕ) :=
      if h : state p n ≠ state p (n+1) then p.2.2 ⟨(n,state p n,state p (n+1)),h⟩ else 0
    let τ (p : U) (n : ℕ) := ∑ k ∈ Finset.range n,hold p k
    ∃ V : ℝ≥0×U→ℝ×E, Measurable V ∧
      ∀ p : U, (∀ n t, ContinuousWithinAt (drv p n) (Ici t) t) →
        ∀ (t : ℝ≥0) (n : ℕ), τ p n ≤ t → t < τ p (n+1) →
          V (t,p) = ((∑ k ∈ Finset.range n,(drv p k (hold p k)+mark p k))+drv p n (t-τ p n),state p n) := by sorry
