-- Prove2me | Theorems.hex_6f.hex_83.Thm_LoeffenRenaud2010_Bridges_actual_constant_left_exponential_approximation
-- name    : LoeffenRenaud2010.Bridges.actual_constant_left_exponential_approximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:23:55.656847+00:00
-- url     : https://prove2.me/theorems/6f83757f-2c8c-566c-bebe-21d38d315e14
-- title:
--   Finite exponentials approximate a smooth function with constant left tail in C²
-- statement:
--   Transform to exponential coordinates, approximate with a polynomial, and transfer both derivative errors back.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Polynomial
open scoped Polynomial ContDiff BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_constant_left_exponential_approximation (w : ℝ → ℝ) (L S B ε : ℝ)
    (hC : ContDiff ℝ 2 w) (hN : ∀ t ≤ -L, w t = S) (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ),
      let f := fun z => ∑ i ∈ Finset.range N, c i * Real.exp ((i : ℝ)*z)
      ContDiff ℝ 2 f ∧ ∀ z ≤ B, |f z-w z| ≤ ε ∧
        |deriv f z-deriv w z| ≤ ε ∧ |deriv (deriv f) z-deriv (deriv w) z| ≤ ε := by
  sorry
