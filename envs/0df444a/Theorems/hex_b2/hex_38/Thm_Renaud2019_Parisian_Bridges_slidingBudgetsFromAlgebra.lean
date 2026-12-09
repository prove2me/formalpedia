-- Prove2me | Theorems.hex_b2.hex_38.Thm_Renaud2019_Parisian_Bridges_slidingBudgetsFromAlgebra
-- name    : Renaud2019.Parisian.Bridges.slidingBudgetsFromAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:44:51.741411+00:00
-- url     : https://prove2.me/theorems/b238781e-8a79-530d-b884-625400f4eb3c
-- title:
--   Sliding budgets from algebra
-- statement:
--   The sliding budgets from algebra step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_96.hex_03.Thm_Renaud2019_Parisian_Bridges_lowerMaskedTerminalDifference
import Theorems.hex_64.hex_71.Thm_Renaud2019_Parisian_Bridges_slidingInitialTerminalBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.slidingBudgetsFromAlgebra {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T Q₀ : ℝ) (hT : 0 ≤ T) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1})
    (B G : ℝ → Ω → ℝ) (F : ℕ → ℝ → Ω → ℝ)
    (hmB : Measurable (Function.uncurry B)) (hmG : Measurable (Function.uncurry G))
    (hmF : ∀ n, Measurable (Function.uncurry (F n)))
    (hB : ∀ s ω, 0 ≤ B s ω ∧ B s ω ≤ 1) (hG : ∀ s ω, 0 ≤ G s ω ∧ G s ω ≤ 1)
    (hF : ∀ n s ω, 0 ≤ F n s ω ∧ F n s ω ≤ 1) :
    let Q (s : ℝ) := ∫ ω in S s, B s ω*G s ω ∂P
    let C (n : ℕ) (s : ℝ) := ∫ ω in S s, B s ω*(F n s ω-G (s+h n) ω) ∂P
    let Z (n : ℕ) (s : ℝ) := ∫ ω in S s, B s ω*(F n s ω-G s ω) ∂P
    let J (n : ℕ) (s : ℝ) := ∫ ω in S s, (B (s+h n) ω-B s ω)*G (s+h n) ω ∂P
    Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 Q₀) →
    Tendsto (fun n => ∫ v in Ioo (0:ℝ) 1, Q (h n*v)) atTop (𝓝 Q₀) ∧
    ∀ n,
      (∫ s in Ioo (0:ℝ) T,C n s)/(h n) - (∫ v in Ioo (0:ℝ) 1,Q (h n*v)) ≤
        (∫ s in Ioo (0:ℝ) T,Z n s)/(h n) + (∫ s in Ioo (0:ℝ) T,J n s)/(h n) := by sorry
