-- Prove2me | Theorems.hex_d9.hex_f0.Thm_erdos243_prefix_lcm_reduction
-- name    : erdos243_prefix_lcm_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T13:24:13.977623+00:00
-- url     : https://prove2.me/theorems/d9f01ec1-ba7b-5427-9cb1-e57bd457238e
-- title:
--   Prefix-LCM Sylvester defect reduction for Erdos 243
-- statement:
--   Reduces Erdos 243 (eventual Sylvester recurrence for rapidly growing rational-sum sequences) to tail centering and LCM-weighted defect irrationality.

import Mathlib

open Filter Finset
open scoped Topology

theorem erdos243_prefix_lcm_reduction
    (h₁ : ∀ (a : ℕ → ℕ) (S : ℚ), StrictMono a →
      (∀ᶠ n in atTop, 3 * a n ^ 2 ≤ 4 * a (n + 1) ∧ 4 * a (n + 1) ≤ 5 * a n ^ 2) →
      HasSum (fun i ↦ (1 : ℚ) / a i) S →
      ∀ᶠ n in atTop,
        let R := S - ∑ i ∈ range n, (1 : ℚ) / a i
        0 < R ∧ (a n : ℚ) * R ≤ 2 ∧ 2 * |((a n : ℚ) - 1) * R - 1| < R)
    (h₂ : ∀ (a : ℕ → ℕ), StrictMono a →
      Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1) →
      (∃ K : ℕ, ∀ᶠ n in atTop,
        let L := (range n).lcm (fun i ↦ max (a i) 1)
        (a n : ℚ) ^ 3 ≤ K * (L : ℚ) * |(a n : ℚ) ^ 2 - a n + 1 - a (n + 1)|) →
      ¬ Summable (fun i ↦ (1 : ℚ) / a i)) :
    ∀ (a : ℕ → ℕ), StrictMono a →
      Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1) →
      Summable ((1 : ℚ) / a ·) →
        ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by sorry
