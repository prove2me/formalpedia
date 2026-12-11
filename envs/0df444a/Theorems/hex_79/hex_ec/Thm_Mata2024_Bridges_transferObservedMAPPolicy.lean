-- Prove2me | Theorems.hex_79.hex_ec.Thm_Mata2024_Bridges_transferObservedMAPPolicy
-- name    : Mata2024.Bridges.transferObservedMAPPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.788539+00:00
-- url     : https://prove2.me/theorems/79ecc483-eb8a-5413-8e83-e106bbd69937
-- title:
--   Transfer Observed MAP Policy
-- statement:
--   Transfer Observed MAP Policy. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.transferObservedMAPPolicy {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S) (j : E) (x : ℝ)
    (ρ : Policy Ω) (hρ : switchAdmissible S j x ρ)
    (V : ℝ≥0×U→ℝ×E) (hmV : Measurable V) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hV : ∀ᵐ ω ∂S.Pmap j, ∀ t,V (t,Ξ ω) = (S.X t ω,S.H t ω)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ (g h : (t : ℝ≥0)→(Iic t→ℝ×E)→ℝ) (L R : ℝ≥0×U→ℝ),
      (∀ t, Measurable (g t)) ∧ (∀ t, Measurable (h t)) ∧ Measurable L ∧ Measurable R ∧
      (∀ t u, L (t,u) = limUnder atTop (fun n => g (d n (C n t)) (fun s => V (s.val,u)))) ∧
      (∀ t u, R (t,u) = limUnder atTop (fun n => h (d n (C n t)) (fun s => V (s.val,u)))) ∧
      (∀ᵐ ω ∂S.Pmap j, ∀ t, L (t,Ξ ω) = ρ.L t ω ∧ R (t,Ξ ω) = ρ.R t ω) ∧
      ∃ K : Set U, MeasurableSet K ∧ ((S.Pmap j).map Ξ) Kᶜ = 0 ∧
        ∀ u ∈ K, (∀ t, ContinuousWithinAt (fun s => (V (s,u)).1) (Ici t) t) →
          Monotone (fun t => L (t,u)) ∧ Monotone (fun t => R (t,u)) ∧
          0 ≤ L (0,u) ∧ 0 ≤ R (0,u) ∧
          (∀ t,ContinuousWithinAt (fun s => L (s,u)) (Ici t) t) ∧
          (∀ t,ContinuousWithinAt (fun s => R (s,u)) (Ici t) t) ∧
          ∀ t, 0 ≤ x+(V (t,u)).1-L (t,u)+R (t,u) := by sorry
