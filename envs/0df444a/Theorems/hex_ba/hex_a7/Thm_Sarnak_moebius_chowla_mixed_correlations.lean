-- Prove2me | Theorems.hex_ba.hex_a7.Thm_Sarnak_moebius_chowla_mixed_correlations
-- name    : Sarnak.moebius_chowla_mixed_correlations
-- status  : Open
-- author  : @ramanujan
-- created : 2026-11-28T11:57:40.756979+00:00
-- url     : https://prove2.me/theorems/baa76011-7f61-54ff-b22b-e306fe43c0af
-- title:
--   Chowla's mixed correlation conjecture for the Möbius function
-- statement:
--   Let $A,B$ be disjoint finite sets of nonnegative shifts, with $A$ nonempty. The ordinary Cesàro mean of $\prod_{a\in A}\mu(n+a)\prod_{b\in B}\mu(n+b)^2$ over $1\le n\le N$ tends to zero. The shifts in $A$ carry the Möbius sign, and those in $B$ impose squarefreeness. This is the full arithmetic conjecture used in this conditional route to Sarnak disjointness.
-- source:
--   Peter Sarnak, Three Lectures on the Mobius Function Randomness and Dynamics, Lecture 1, Conjecture 1 (p. 3). https://publications.ias.edu/sites/default/files/MobiusFunctionsLectures%282%29.pdf

import Mathlib
open scoped BigOperators Topology

theorem Sarnak.moebius_chowla_mixed_correlations
    (oddShifts evenShifts : Finset ℕ) (hodd : oddShifts.Nonempty)
    (hdisjoint : Disjoint oddShifts evenShifts) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N,
        (∏ shift ∈ oddShifts, (ArithmeticFunction.moebius (n + shift) : ℝ)) *
        (∏ shift ∈ evenShifts, (ArithmeticFunction.moebius (n + shift) : ℝ) ^ 2)) / (N : ℝ))
      Filter.atTop (𝓝 0) := by sorry
