-- Prove2me | Theorems.hex_cf.hex_00.Thm_Kyprianou_Ch10_Round10_expNegExtended_specs
-- name    : Kyprianou.Ch10.Round10.expNegExtended_specs
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T15:58:16.326487+00:00
-- url     : https://prove2.me/theorems/cf00e5a8-8a7a-55ca-9099-c7c4dfa35911
-- title:
--   Value facts of the extended exponential that carries the extinction probability
-- statement:
--   At the zero parameter the extended exponential is one, at the infinite parameter it is zero, it is never negative, and on a strictly positive finite parameter it lies strictly between zero and one. These are the links between the Grey root formula and the strictly subunit extinction probability of the faithful Corollary 10.6.
-- source:
--   Kyprianou (2006), Chapter 10; round ten repair and decomposition cards

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The value facts of the extended exponential that carries the extinction
probability.

At the zero parameter it is one, at the infinite parameter it is zero, it is
never negative, and on a strictly positive finite parameter it is strictly
between zero and one.

These are the links between the Grey root formula

    extinctionProbability Y x =
      expNegExtended (rightmostRoot (psi T) * x)

and the strictly subunit extinction probability of the faithful Corollary 10.6,
which is the one the published counterexample does not settle. -/

theorem Kyprianou.Ch10.Round10.expNegExtended_specs :
    ∀ v : ℝ≥0∞,
      Kyprianou.Ch10.Immigration.expNegExtended 0 = 1 ∧
      Kyprianou.Ch10.Immigration.expNegExtended (⊤ : ℝ≥0∞) = 0 ∧
      (∀ w : ℝ≥0∞, 0 ≤ Kyprianou.Ch10.Immigration.expNegExtended w) ∧
      (0 < v → v < (⊤ : ℝ≥0∞) →
        0 < Kyprianou.Ch10.Immigration.expNegExtended v ∧
        Kyprianou.Ch10.Immigration.expNegExtended v < 1) := by
  sorry
