-- Prove2me | Theorems.hex_a9.hex_86.Thm_Noba2021_Bridges_compoundPoissonLawDominates
-- name    : Noba2021.Bridges.compoundPoissonLawDominates
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:30:36.728304+00:00
-- url     : https://prove2.me/theorems/a98695da-65c3-51f2-a4ef-87abdc45e752
-- title:
--   Compound Poisson law includes its one-jump component
-- statement:
--   The convolution series is a probability law with the correct exponent and dominates its one-jump measure.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory
set_option autoImplicit false

theorem Noba2021.Bridges.compoundPoissonLawDominates (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ENNReal.ofReal (Real.exp (-(ν univ).toReal)) • ν ≤ μ ∧
      ∀ ξ : ℝ, charFun μ ξ = Complex.exp (charFun ν ξ - (↑(ν univ).toReal : ℂ)) := by sorry
