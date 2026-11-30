-- Prove2me | Theorems.hex_b0.hex_0e.Thm_GRH_higher_prime_power_slope_tail_dyadic_energy
-- name    : GRH.higher_prime_power_slope_tail_dyadic_energy
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:20:05.569942+00:00
-- url     : https://prove2.me/theorems/b00e0c03-df39-5f94-acc2-46f1acd19e46
-- title:
--   A uniform dyadic mean-square bound for the higher-prime-power slope error
-- statement:
--   Weight the nonprime von Mangoldt terms by any real numbers of absolute value at most one. Beyond a cutoff k, their reciprocal-weighted tail has absolute value at most a universal constant divided by sqrt(k). On every interval from Y through 2Y-1, the sum of its squared values is bounded by the square of that same constant. This controls the change in the corrected prime slope caused by removing proper prime powers.
-- source:
--   Application of the square-root prime-only comparison https://prove2.me/theorems/922c108c-dd43-4d15-a870-c47d5fbcb184 to the signed-slope mean-square approach to https://prove2.me/theorems/bcdc1c37-1d9b-4169-9472-b95a87c49451.

import Mathlib
open Finset ArithmeticFunction

theorem GRH.higher_prime_power_slope_tail_dyadic_energy : ∃ E : ℝ, 0 ≤ E ∧ ∀ (b : ℕ → ℝ), (∀ n, |b n| ≤ 1) →
    let f : ℕ → ℝ := fun n => (if n.Prime then 0 else vonMangoldt n) * b n / n
    let T : ℕ → ℝ := fun k => (∑' n : ℕ, f n) - ∑ n ∈ range (k+1), f n
    (∀ k : ℕ, 1 ≤ k → |T k| ≤ E/Real.sqrt k) ∧
      ∀ Y : ℕ, 1 ≤ Y → ∑ k ∈ Ico Y (2*Y), (T k)^2 ≤ E^2 := by sorry
