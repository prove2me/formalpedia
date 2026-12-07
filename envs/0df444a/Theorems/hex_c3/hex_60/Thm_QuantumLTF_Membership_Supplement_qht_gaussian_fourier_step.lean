-- Prove2me | Theorems.hex_c3.hex_60.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_fourier_step
-- name    : QuantumLTF.Membership.Supplement.qht_gaussian_fourier_step
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:18:12.829316+00:00
-- url     : https://prove2.me/theorems/c3604ac1-de59-5bab-90f0-de20309b60ca
-- title:
--   Fourier transform of a Gaussian with linear and constant terms
-- statement:
--   For complex coefficients with positive real quadratic width, the Fourier transform of the Gaussian exponential with linear and constant terms is the explicit Gaussian obtained by completing the square. The constant term is retained exactly. This gives one algebraic step in the oscillator chirp factorization.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
open MeasureTheory
open scoped FourierTransform
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.qht_gaussian_fourier_step (A B C : ℂ) (hA : 0 < A.re) (y : ℝ) :
    𝓕 (fun x : ℝ =>
      Complex.exp (-(Real.pi:ℂ)*A*x^2+2*(Real.pi:ℂ)*B*x+C)) y =
      (1 / A^(1/2:ℂ)) * Complex.exp (-(Real.pi:ℂ)/A*((y:ℂ)+Complex.I*B)^2+C) := by sorry
