-- Prove2me | Theorems.hex_b7.hex_8a.Thm_Renaud2019_Parisian_Bridges_boundedWindowKernelUnique
-- name    : Renaud2019.Parisian.Bridges.boundedWindowKernelUnique
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:56:15.72474+00:00
-- url     : https://prove2.me/theorems/b78a7962-8f20-5d1a-b15f-194de05d10fe
-- title:
--   Uniqueness for bounded upper window equations
-- statement:
--   Convert the nonnegative density to a finite kernel, iterate the uniform contraction on the active window, and extend equality off the window by the equation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_29.hex_64.Thm_Renaud2019_Parisian_Bridges_upperExitContraction
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory Set Filter Renaud2019.Parisian
open scoped ENNReal
noncomputable section

theorem Renaud2019.Parisian.Bridges.boundedWindowKernelUnique (a : ℝ) (ha : 0 ≤ a)
    (k : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (hkm : ∀ x ≤ a, Measurable (k x)) (hkn : ∀ x ≤ a, ∀ y ∈ Icc 0 a, 0 ≤ k x y)
    (hb : ∀ x ≤ a, 0 ≤ b x)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hfin : ∀ x ≤ a, (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (k x y)) < ⊤)
    (hcap : ∀ x ∈ Icc 0 a, (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (k x y)) ≤ ENNReal.ofReal c)
    (F : ℝ → ℝ≥0∞) (V : ℝ → ℝ) (hF : Measurable F) (hV : Measurable V)
    (hF1 : ∀ x, F x ≤ 1) (hV0 : ∀ x ≤ a, 0 ≤ V x) (hV1 : ∀ x ≤ a, V x ≤ 1)
    (hEF : ∀ x ≤ a, F x = ENNReal.ofReal (b x) +
      (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (k x y)*F y))
    (hEV : ∀ x ≤ a, V x = b x + (∫ y in Icc (0:ℝ) a, k x y*V y)) :
    ∀ x ≤ a, F x = ENNReal.ofReal (V x) := by sorry
