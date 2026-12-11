-- Prove2me | Theorems.hex_50.hex_5b.Thm_Mata2024_Bridges_countableObservedPolicyFamily
-- name    : Mata2024.Bridges.countableObservedPolicyFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:54.708023+00:00
-- url     : https://prove2.me/theorems/505ba34b-ecd7-5e2d-844a-7ad2ca1cfbb7
-- title:
--   Countable Observed Policy Family
-- statement:
--   Countable Observed Policy Family. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.countableObservedPolicyFamily {Ω E C U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (z : ℕ→ℝ) (ρ : ℕ→Policy Ω) (hρ : ∀ n,switchAdmissible S j (z n) (ρ n))
    (V : ℝ≥0×U→ℝ×E) (hmV : Measurable V) (Ξ₀ Ξ₁ : Ω→U) (hmΞ : Measurable Ξ₀)
    (hV : ∀ᵐ ω ∂S.Pmap j, ∀ t,V (t,Ξ₀ ω) = (S.X t ω,S.H t ω))
    (hV' : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      ContinuousWithinAt (fun s => (V (s,Ξ₁ ω)).1) (Ici t) t)
    (Y : Ω→C×U) (hmY : Measurable Y) (hY : ∀ ω,(Y ω).2 = Ξ₁ ω)
    (μ : Measure C) (hLaw : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map Y =
      μ.prod ((S.Pmap j).map Ξ₀) ∨ S.Pmap i {ω | S.state 1 ω = j} = 0) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C₀ (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ (g h : ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ) (L R : ℕ→ℝ≥0×U→ℝ),
      (∀ n t, Measurable (g n t)) ∧ (∀ n t, Measurable (h n t)) ∧
      (∀ n, Measurable (L n)) ∧ (∀ n, Measurable (R n)) ∧
      (∀ n t u, L n (t,u) = limUnder atTop (fun m => g n (d m (C₀ m t)) (fun s => V (s.val,u)))) ∧
      (∀ n t u, R n (t,u) = limUnder atTop (fun m => h n (d m (C₀ m t)) (fun s => V (s.val,u)))) ∧
      (∀ᵐ ω ∂S.Pmap j, ∀ n t, L n (t,Ξ₀ ω) = (ρ n).L t ω ∧ R n (t,Ξ₀ ω) = (ρ n).R t ω) ∧
      (∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ n,
        Monotone (fun t => L n (t,Ξ₁ ω)) ∧ Monotone (fun t => R n (t,Ξ₁ ω)) ∧
        0 ≤ L n (0,Ξ₁ ω) ∧ 0 ≤ R n (0,Ξ₁ ω) ∧
        (∀ t,ContinuousWithinAt (fun s => L n (s,Ξ₁ ω)) (Ici t) t) ∧
        (∀ t,ContinuousWithinAt (fun s => R n (s,Ξ₁ ω)) (Ici t) t) ∧
        ∀ t, 0 ≤ z n+(V (t,Ξ₁ ω)).1-L n (t,Ξ₁ ω)+R n (t,Ξ₁ ω)) := by sorry
