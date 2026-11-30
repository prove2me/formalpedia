-- Prove2me | Theorems.hex_7c.hex_ae.Thm_ProbabilityTheory_centralMoment_two_mul_gaussianReal_BM8fd8dc52
-- name    : ProbabilityTheory.centralMoment_two_mul_gaussianReal_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:24:59.497634+00:00
-- url     : https://prove2.me/theorems/7cae7e6a-3a0d-5c95-b2dd-2f7ea7f9d0ca
-- title:
--   Probability Theory: central Moment two mul gaussian Real
-- statement:
--   The source theorem `ProbabilityTheory.centralMoment_two_mul_gaussianReal` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/Moment.lean#L13-L140

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real



open MeasureTheory
open scoped NNReal

open ProbabilityTheory

theorem ProbabilityTheory.centralMoment_two_mul_gaussianReal_BM8fd8dc52 (μ : ℝ) (σ : ℝ≥0) (n : ℕ) :
    centralMoment id (2 * n) (gaussianReal μ (σ^2))
    = σ ^ (2 * n) * Nat.doubleFactorial (2 * n - 1) := by sorry
