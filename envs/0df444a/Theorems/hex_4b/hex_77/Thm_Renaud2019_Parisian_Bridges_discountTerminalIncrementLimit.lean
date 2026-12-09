-- Prove2me | Theorems.hex_4b.hex_77.Thm_Renaud2019_Parisian_Bridges_discountTerminalIncrementLimit
-- name    : Renaud2019.Parisian.Bridges.discountTerminalIncrementLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:54.681741+00:00
-- url     : https://prove2.me/theorems/4b77a96d-b03d-545d-9548-844d8e205a25
-- title:
--   Discount terminal increment limit
-- statement:
--   The discount terminal increment limit step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.discountTerminalIncrementLimit (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D B b f : ℝ → ℝ) (hmX : Measurable X) (hD : Monotone D)
    (hX : ∀ s > 0, ContinuousWithinAt X (Ici s) s)
    (K : ℝ≥0) (hmB : Measurable B) (hB : LipschitzOnWith K B (Ici 0))
    (hd : ∀ᵐ s ∂volume, 0 < s → HasDerivAt B (b s) s)
    (x T M : ℝ) (hM : 0 ≤ M) (hf : Continuous f) (hfb : ∀ y, ‖f y‖ ≤ M)
    (S : Set ℝ) (hmS : MeasurableSet S) :
    let U (s : ℝ) := x+X s-D s
    Tendsto (fun n => ∫ s in Ioo (0:ℝ) T, S.indicator
      (fun s => ((B (s+h n)-B s)/h n)*f (U (s+h n))) s) atTop
      (𝓝 (∫ s in Ioo (0:ℝ) T, S.indicator (fun s => b s*f (U s)) s)) := by sorry
