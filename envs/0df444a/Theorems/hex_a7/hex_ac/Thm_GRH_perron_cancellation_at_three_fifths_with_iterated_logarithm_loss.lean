-- Prove2me | Theorems.hex_a7.hex_ac.Thm_GRH_perron_cancellation_at_three_fifths_with_iterated_logarithm_loss
-- name    : GRH.perron_cancellation_at_three_fifths_with_iterated_logarithm_loss
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T13:16:10.919617+00:00
-- url     : https://prove2.me/theorems/a7ace187-357b-5b65-aad4-cdc0efd0c1f6
-- title:
--   Perron cancellation at exponent three fifths with an explicit iterated-logarithm factor
-- statement:
--   Let H=1+log(2|t|+3) and L=1+log(N+1). A bounded-coefficient Dirichlet series with a holomorphic continuation of size O(H³) on the strip of width d/(H^(2/3)(1+log H)) has partial sums bounded by K(N+1) exp(-c(L/(1+log L))^(3/5)).
-- source:
--   Masullo Riemann hypothesis specialization, assigned centered Möbius progression bilinear estimate. https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 The accepted finite truncation estimate at a half integer. https://prove2.me/theorems/c66530e9-647d-425a-9660-ddbe60ac0c79

import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

theorem GRH.perron_cancellation_at_three_fifths_with_iterated_logarithm_loss (a : ℕ → ℂ) (G : ℂ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (heq : ∀ s : ℂ, 1 < s.re → G s = LSeries a s)
    (d C : ℝ) (hd : 0 < d) (hd8 : d ≤ 1/8) (hC : 0 ≤ C)
    (hc : ∀ s : ℂ, 1-d/((1+Real.log (|2*s.im|+3))^(2/3:ℝ)*(1+Real.log (1+Real.log (|2*s.im|+3)))) ≤ s.re → s.re ≤ 2 →
      DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ C*(1+Real.log (|2*s.im|+3))^3) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      Real.exp (c*((1+Real.log ((N:ℝ)+1))/(1+Real.log (1+Real.log ((N:ℝ)+1))))^(3/5:ℝ)) * ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤
        K*((N:ℝ)+1) := by sorry
