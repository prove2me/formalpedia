-- Prove2me | Theorems.hex_c9.hex_ff.Thm_GRH_finite_signed_prime_prefix_average_equals_ramp_difference
-- name    : GRH.finite_signed_prime_prefix_average_equals_ramp_difference
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T05:10:12.270854+00:00
-- url     : https://prove2.me/theorems/c9ff152c-8966-4083-bd08-b3b71daa94a3
-- title:
--   An exact finite identity for signed prefix averages and ramp endpoints
-- statement:
--   For any real sequence with zero initial term, any correction slope and integers 1 ≤ k ≤ M, the weighted prefix average equals a single weighted sum. Adding its initial corrected ramp gives exactly k/M times the terminal corrected ramp.
-- source:
--   Finite summation for the prime-average windows https://prove2.me/theorems/67aa0f0e-8dc0-4601-8982-550e8395066b.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.finite_signed_prime_prefix_average_equals_ramp_difference (f : ℕ → ℝ) (hf : f 0 = 0) (d : ℝ) (k M : ℕ)
    (hk : 1 ≤ k) (h : k ≤ M) :
    let V := (k:ℝ) * ∑ n ∈ Ico k M, (∑ i ∈ range (n+1), f i) / ((n:ℝ)*((n:ℝ)+1))
    let W := ∑ i ∈ range (M+1), f i * ((k:ℝ)/(max k i:ℕ) - (k:ℝ)/M)
    let P := fun n : ℕ => (∑ i ∈ range (n+1), f i*max ((n:ℝ)/i-1) 0) + (n:ℝ)*d
    V = W ∧ P k + V = ((k:ℝ)/M)*P M := by sorry
