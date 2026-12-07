-- Prove2me | Theorems.hex_59.hex_b3.Thm_id_law_root_sequence
-- name    : id_law_root_sequence
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:42:48.733494+00:00
-- url     : https://prove2.me/theorems/59b3e152-7f3d-5541-a2dd-e82a9cd8144a
-- title:
--   Root sequence for an infinitely divisible law
-- statement:
--   Let $\mu$ be an infinitely divisible probability measure on $\mathbb{R}_{\ge 0}$, so that for every $n \ge 1$ there is a probability measure $\nu$ with $\mu = \nu^{*n}$. Then the $n$-th roots can be chosen simultaneously as a single sequence: there is a sequence $(\mu_n)$ of probability measures on $\mathbb{R}_{\ge 0}$ such that $\mu = \mu_n^{*n}$ for every $n \ge 1$. The value at $n = 0$ is unconstrained (the Dirac mass at $0$) and is never used.
--
--   This is the choice step that turns the existential form of infinite divisibility into the triangular array the vague-limit argument runs on.
--
--   **Formalization Note** The convolution power is the StochLean recursion `Measure.iteratedConv`.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (a.1)/(d); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5.

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open scoped NNReal ENNReal

theorem id_law_root_sequence
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hID : ProbabilityTheory.IsInfinitelyDivisible μ) :
    ∃ μₙ : ℕ → Measure ℝ≥0, (∀ n, IsProbabilityMeasure (μₙ n)) ∧
      ∀ n, 0 < n → μ = (μₙ n).iteratedConv n := by sorry
