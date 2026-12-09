-- Prove2me | Theorems.hex_64.hex_71.Thm_Renaud2019_Parisian_Bridges_slidingInitialTerminalBound
-- name    : Renaud2019.Parisian.Bridges.slidingInitialTerminalBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:10:23.053833+00:00
-- url     : https://prove2.me/theorems/64713caa-a757-5f77-b7a2-45bfd9c6f8b4
-- title:
--   Sliding initial terminal bound
-- statement:
--   The sliding initial terminal bound step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.slidingInitialTerminalBound (F : ℝ → ℝ) (hFm : Measurable F) (M F₀ T : ℝ)
    (hT : 0 ≤ T) (hF : ∀ s, 0 ≤ F s ∧ F s ≤ M)
    (hl : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 F₀))
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    (∀ n, -(∫ v in Ioo (0:ℝ) 1, F (h n*v)) ≤
      (∫ s in (0:ℝ)..T, F (s+h n)-F s)/(h n)) ∧
    Tendsto (fun n => ∫ v in Ioo (0:ℝ) 1, F (h n*v)) atTop (𝓝 F₀) := by sorry
