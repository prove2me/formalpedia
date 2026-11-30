-- Prove2me | Theorems.hex_9b.hex_c4.Thm_GRH_finite_dyadic_binomial_reconstruction_of_a_bounded_generating_function
-- name    : GRH.finite_dyadic_binomial_reconstruction_of_a_bounded_generating_function
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T15:45:09.151303+00:00
-- url     : https://prove2.me/theorems/9bc4d284-55bb-41c5-b242-a4b99aa7d149
-- title:
--   Dyadic binomial reconstruction with a degree-dependent error
-- statement:
--   For coefficients bounded in modulus by one, the generating function at z=x+rt, 0≤t≤2/3, is approximated by its first 2(j+1) finite Taylor coefficients with absolute error at most 3. A bound C for only the first M coefficients gives the explicit bound 3C+2D·2^(−M)+3 for the whole generating function.
-- source:
--   Developed for the Masullo RH specialization and the centered Möbius progression problem on Prove2Me. Elementary dyadic interpolation of a bounded ordinary generating function.

import Definitions.hex_7a.hex_57.Def_GRH_BinomialMoebius
open Finset GRH.BinomialMoebius

theorem GRH.finite_dyadic_binomial_reconstruction_of_a_bounded_generating_function (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (j : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 2/3) :
    let z := center j+radius j*t
    let F := ∑' n : ℕ, a n*(z^n:ℝ)
    ‖F-(∑ k ∈ range (orders j), moment a j k*(t^k:ℝ))‖ ≤ 3 ∧
    (∀ C : ℝ, 0 ≤ C → (∀ k<orders j, ‖moment a j k‖ ≤ C) → ‖F‖ ≤ 3*C+3) ∧
    ∀ M : ℕ, M ≤ orders j → ∀ C : ℝ, 0 ≤ C → (∀ k<M, ‖moment a j k‖ ≤ C) →
      ‖F‖ ≤ 3*C+2*(scale j:ℝ)*(1/2:ℝ)^M+3 := by sorry
