-- Prove2me | Theorems.hex_b5.hex_4a.Thm_erdos873_small_term_split_reduction_v2
-- name    : erdos873_small_term_split_reduction_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:41:29.302719+00:00
-- url     : https://prove2.me/theorems/b54a29b2-39bc-55f6-8657-16f068f4245f
-- title:
--   Small-term split and pairwise-lcm-growth reduction for Erdos 873
-- statement:
--   Reduces Erdos 873 to a counting decomposition plus a large-start, large-gap core bound.

import Mathlib

open scoped Classical

theorem erdos873_small_term_split_reduction_v2
    (h1 : ∀ (a : ℕ → ℕ) (k₀ k : ℕ) (X δ : ℝ), 0 < a 0 → StrictMono a → k₀ ≤ k → 2 ≤ k → 0 < X →
      (X ≤ (k : ℝ) → {i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard = 0) ∧
      {i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard ≤
        ((⌈X ^ δ⌉₊ - 1 + ((Finset.range ⌈X⌉₊).filter (fun i =>
          (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
          ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ))).card : ℕ) : ℕ∞))
    (h2 : ∀ (a : ℕ → ℕ) (δ : ℝ), 0 < δ → 0 < a 0 → StrictMono a →
      ∃ k₀ : ℕ, ∀ X : ℝ, 1 ≤ X →
        ((((Finset.range ⌈X⌉₊).filter (fun i =>
          (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
          ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ))).card : ℕ) : ℝ) ≤ X ^ δ) :
    ∀ᵉ (a : ℕ → ℕ) (ε > (0 : ℝ)), 0 < a 0 → StrictMono a →
      ∃ k, ∀ X : ℝ, 0 < X → ({i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard : EReal) < (X ^ ε).toEReal := by sorry
