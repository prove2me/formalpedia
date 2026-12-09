-- Prove2me | Theorems.hex_93.hex_f6.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanLinearGrowth
-- name    : Renaud2019.Parisian.Bridges.m4FiniteBellmanLinearGrowth
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:15:00.403349+00:00
-- url     : https://prove2.me/theorems/93f62517-6a57-5d46-bc1b-fe13080eedcc
-- title:
--   Finite-grid Bellman linear growth bound
-- statement:
--   Apply the affine growth estimate to the finite expected positive reserve increment and add the current funded payment.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- A finite-payments Bellman step preserves a finite linear funding
bound. Only the positive part of the one-step increment is needed. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteBellmanLinearGrowth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X)
    (w : ℝ → Ω → ℝ≥0∞) (hw : ∀ z ω, w z ω ≤ 1) (V : ℝ → ℝ≥0∞)
    (c K : ℝ≥0∞) (hV : ∀ z, V z ≤ c*ENNReal.ofReal (max 0 z)+K)
    (x : ℝ) :
    (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x),
      ENNReal.ofReal d + (∫⁻ ω, w (x-d) ω*V (x-d+X ω) ∂P))
    ≤ (c+1)*ENNReal.ofReal (max 0 x) + (K+c*(∫⁻ ω, ENNReal.ofReal (max 0 (X ω)) ∂P)) := by sorry
