-- Prove2me | Theorems.hex_5d.hex_69.Thm_Mata2024_Bridges_adaptedObservedSuffixPolicy
-- name    : Mata2024.Bridges.adaptedObservedSuffixPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.253108+00:00
-- url     : https://prove2.me/theorems/5d692157-bcd4-5bec-aaf1-477c726f8b9e
-- title:
--   Adapted Observed Suffix Policy
-- statement:
--   Adapted Observed Suffix Policy. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.adaptedObservedSuffixPolicy {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (V : ℝ≥0×U→ℝ×E) (hV : Measurable V) (Ξ : Ω→U) (hΞ : Measurable Ξ)
    (hShift : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V (t,Ξ ω) = (S.X (S.hold 0 ω+t) ω-S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω))
    (hT : IsStoppingTime (S.Fmap i) (fun ω => (S.hold 0 ω : WithTop ℝ≥0)))
    (K : ℝ≥0→Ω→ℕ) (hK : Adapted (S.Fmap i) K)
    (D : ℝ≥0→Set Ω) (hD : ∀ t, MeasurableSet[S.Fmap i t] (D t))
    (hD' : ∀ᵐ ω ∂S.Pmap i, ∀ t, ω ∈ D t → S.hold 0 ω ≤ t ∧ S.state 1 ω = j)
    (G : (ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ)) (hG : ∀ k t, Measurable (G k t)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    Adapted (S.Fmap i) (fun t ω => if ω ∈ D t then
      limUnder atTop (fun n => G (K t ω) (d n (C n (t-S.hold 0 ω))) (fun s => V (s.val,Ξ ω)))
      else 0) := by sorry
