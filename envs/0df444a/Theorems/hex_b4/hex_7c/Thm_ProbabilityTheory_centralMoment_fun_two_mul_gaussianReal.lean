-- Prove2me | Theorems.hex_b4.hex_7c.Thm_ProbabilityTheory_centralMoment_fun_two_mul_gaussianReal
-- name    : ProbabilityTheory.centralMoment_fun_two_mul_gaussianReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:24:59.973041+00:00
-- url     : https://prove2.me/theorems/b47c1e90-af04-46a6-b088-dfa6621dc41b
-- title:
--   Probability Theory: central Moment fun two mul gaussian Real
-- statement:
--   The source theorem `ProbabilityTheory.centralMoment_fun_two_mul_gaussianReal` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/Moment.lean#L142-L145

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real



open MeasureTheory
open scoped NNReal

open ProbabilityTheory

theorem ProbabilityTheory.centralMoment_fun_two_mul_gaussianReal (μ : ℝ) (σ : ℝ≥0) (n : ℕ) :
    centralMoment (fun x ↦ x) (2 * n) (gaussianReal μ (σ^2))
    = σ ^ (2 * n) * Nat.doubleFactorial (2 * n - 1) := by sorry
