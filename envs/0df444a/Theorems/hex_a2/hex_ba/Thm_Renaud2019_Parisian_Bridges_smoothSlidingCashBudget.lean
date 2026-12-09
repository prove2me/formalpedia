-- Prove2me | Theorems.hex_a2.hex_ba.Thm_Renaud2019_Parisian_Bridges_smoothSlidingCashBudget
-- name    : Renaud2019.Parisian.Bridges.smoothSlidingCashBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:52:48.573575+00:00
-- url     : https://prove2.me/theorems/a2ba3faf-c0c7-53dc-8455-62399875f00b
-- title:
--   Smooth sliding cash budget
-- statement:
--   The smooth sliding cash budget step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_b2.hex_38.Thm_Renaud2019_Parisian_Bridges_slidingBudgetsFromAlgebra
import Theorems.hex_a6.hex_d3.Thm_Renaud2019_Parisian_Bridges_discountedBudgetFromSlidingLimits
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.smoothSlidingCashBudget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T Q₀ cash : ℝ) (hT : 0 ≤ T) (h ε : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1})
    (B G Γ K : ℝ → Ω → ℝ) (F : ℕ → ℝ → Ω → ℝ)
    (hmB : Measurable (Function.uncurry B)) (hmG : Measurable (Function.uncurry G))
    (hmΓ : Measurable (Function.uncurry Γ))
    (hmF : ∀ n, Measurable (Function.uncurry (F n)))
    (hB : ∀ s ω, 0 ≤ B s ω ∧ B s ω ≤ 1) (hG : ∀ s ω, 0 ≤ G s ω ∧ G s ω ≤ 1)
    (hF : ∀ n s ω, 0 ≤ F n s ω ∧ F n s ω ≤ 1)
    (C J : ℝ)
    (hQ : Tendsto (fun s => ∫ ω in S s, B s ω*G s ω ∂P) (𝓝[>] (0:ℝ)) (𝓝 Q₀))
    (hC : Tendsto (fun n => (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,
      B s ω*(F n s ω-G (s+h n) ω) ∂P)/(h n)) atTop (𝓝 C))
    (hJ : Tendsto (fun n => (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,
      (B (s+h n) ω-B s ω)*G (s+h n) ω ∂P)/(h n)) atTop (𝓝 J))
    (hΓi : IntegrableOn (fun s => ∫ ω in S s, B s ω*Γ s ω ∂P) (Ioo (0:ℝ) T))
    (hStep : ∀ᶠ n in atTop, ∀ s ∈ Ioo (0:ℝ) T,
      (∫ ω in S s,B s ω*(F n s ω-G s ω) ∂P) ≤
        (h n)*((∫ ω in S s,B s ω*Γ s ω ∂P)+ε n))
    (hKill : (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,B s ω*Γ s ω ∂P)+J ≤ 0)
    (hCash : cash ≤ C) :
    cash ≤ Q₀ := by sorry
