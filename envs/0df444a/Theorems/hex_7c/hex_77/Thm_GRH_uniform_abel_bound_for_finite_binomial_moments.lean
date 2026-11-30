-- Prove2me | Theorems.hex_7c.hex_77.Thm_GRH_uniform_abel_bound_for_finite_binomial_moments
-- name    : GRH.uniform_abel_bound_for_finite_binomial_moments
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T15:45:14.687291+00:00
-- url     : https://prove2.me/theorems/7c772f35-e174-4b2c-a46d-d1bdc1488227
-- title:
--   Uniform Abel bound for finite binomial moments
-- statement:
--   If every partial sum through N has norm at most A+Bm, then each finite binomial moment through N has norm at most 8A+32DB. The bound is uniform in the order and truncation length.
-- source:
--   Developed for the Masullo RH specialization and the centered Möbius progression problem on Prove2Me. Abel summation and the binomial recurrence.

import Definitions.hex_7a.hex_57.Def_GRH_BinomialMoebius
open Finset GRH.BinomialMoebius

theorem GRH.uniform_abel_bound_for_finite_binomial_moments (a : ℕ → ℂ) (j k N : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (partialBound : ∀ m ≤ N, ‖∑ n ∈ range m, a n‖ ≤ A+B*m) :
    ‖momentAt a N (center j) (radius j) k‖ ≤ 8*A+32*(scale j:ℝ)*B := by sorry
