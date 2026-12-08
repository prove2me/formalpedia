-- Prove2me | Theorems.hex_86.hex_90.Thm_LoeffenRenaud2010_Bridges_polynomial_uniform_C2_approximation
-- name    : LoeffenRenaud2010.Bridges.polynomial_uniform_C2_approximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:23:19.391484+00:00
-- url     : https://prove2.me/theorems/86903f0c-8902-5fa4-b750-39681721cfc0
-- title:
--   Polynomial approximation simultaneously controls two derivatives
-- statement:
--   Approximate the second derivative on the compact band by Weierstrass and integrate the polynomial twice with correct initial derivatives.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Polynomial
open scoped Polynomial Interval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.polynomial_uniform_C2_approximation (f : ℝ → ℝ) (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) :
    ∃ p : ℝ[X],
      (∀ x ∈ Icc (0:ℝ) B, |(p.derivative.derivative).eval x-deriv (deriv f) x| ≤ ε) ∧
      (∀ x ∈ Icc (0:ℝ) B, |p.derivative.eval x-deriv f x| ≤ ε*B) ∧
      (∀ x ∈ Icc (0:ℝ) B, |p.eval x-f x| ≤ ε*B^2) := by
  sorry
