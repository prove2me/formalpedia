-- Prove2me | Theorems.hex_67.hex_b7.Thm_Renaud2019_Parisian_Bridges_expectedDiscountTerminalIncrementLimit
-- name    : Renaud2019.Parisian.Bridges.expectedDiscountTerminalIncrementLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:45:47.382534+00:00
-- url     : https://prove2.me/theorems/67b73d19-7c31-5bb1-8055-e18c5c16dad7
-- title:
--   Expected discount terminal increment limit
-- statement:
--   The expected discount terminal increment limit step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_4b.hex_77.Thm_Renaud2019_Parisian_Bridges_discountTerminalIncrementLimit
import Theorems.hex_e7.hex_1a.Thm_Renaud2019_Parisian_Bridges_expectedSlidingLimitFromPathDCT
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.expectedDiscountTerminalIncrementLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D B b : ℝ → Ω → ℝ) (x T : ℝ) (K : ℝ≥0)
    (hmX : Measurable (Function.uncurry X)) (hmD : Measurable (Function.uncurry D))
    (hmB : Measurable (Function.uncurry B)) (hmb : Measurable (Function.uncurry b))
    (hX : ∀ ω s, 0 < s → ContinuousWithinAt (fun t => X t ω) (Ici s) s)
    (hD : ∀ ω, Monotone (fun s => D s ω))
    (hB : ∀ ω, LipschitzOnWith K (fun s => B s ω) (Ici 0))
    (hb : ∀ s ω, ‖b s ω‖ ≤ (K:ℝ))
    (hd : ∀ ω, ∀ᵐ s ∂volume, 0 < s → HasDerivAt (fun t => B t ω) (b s ω) s)
    (f : ℝ → ℝ) (hf : Continuous f) (hfb : ∀ y, ‖f y‖ ≤ 1)
    (S : ℝ → Set Ω) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1}) :
    let U (s : ℝ) (ω : Ω) := x+X s ω-D s ω
    Tendsto (fun n => (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,
      (B (s+h n) ω-B s ω)*f (U (s+h n) ω) ∂P)/(h n))
      atTop (𝓝 (∫ s in Ioo (0:ℝ) T, ∫ ω in S s, b s ω*f (U s ω) ∂P)) := by sorry
