-- Prove2me | Theorems.hex_d0.hex_a3.Thm_Renaud2019_Parisian_Bridges_chronologicalMeanControlsFundedCash
-- name    : Renaud2019.Parisian.Bridges.chronologicalMeanControlsFundedCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:53:07.659643+00:00
-- url     : https://prove2.me/theorems/d0a36830-d458-576a-ae0f-41ad5db3962e
-- title:
--   Funded dividend atoms respect the gradient bound
-- statement:
--   Interpolate chronologically between the reserves before and after each payout. The whole interpolation stays in the band where the gradient dominates the cash rate.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.chronologicalMeanControlsFundedCash (μ : Measure ℝ) [IsFiniteMeasure μ]
    (X D R B d : ℝ → ℝ) (hmX : Measurable X) (hmD : Measurable D)
    (hmR : Measurable R) (hmB : Measurable B) (hd : Continuous d)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖d y‖ ≤ M)
    (hB : ∀ t, 0 ≤ B t ∧ B t ≤ 1) (A : Set ℝ) (hA : MeasurableSet A)
    (x C α : ℝ) (hα : 0 ≤ α) (hgrad : ∀ y ∈ Icc (0:ℝ) C, α ≤ d y)
    (hU : ∀ᵐ t ∂μ.restrict A, x+X t-D t ∈ Icc (0:ℝ) C)
    (hFund : ∀ᵐ t ∂μ.restrict A, 0 ≤ R t-D t ∧ R t-D t ≤ x+X t-D t) :
    α*(∫ t in A, B t ∂μ) ≤
      ∫ t in A, B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*D t+u*R t))) ∂μ := by sorry
