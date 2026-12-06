-- Prove2me | Theorems.hex_d3.hex_da.Thm_PvsNP_variable_binary_multiplier_requires_exponential_prefix_width
-- name    : PvsNP.variable_binary_multiplier_requires_exponential_prefix_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:28:19.692621+00:00
-- url     : https://prove2.me/theorems/d3da1de1-3e49-51a2-84b5-2c464ae69388
-- title:
--   A single bit of an affine address can require exponential prefix width
-- statement:
--   Write a binary number as two blocks p and q of k+1 digits each. Multiply it by 2^(k+1)+1 and observe bit 2k+1, counting from the least significant bit. Every deterministic most-significant-first program computing this bit must retain at least 2^(k+1) distinct states at the seam between the blocks.
-- source:
--   Euclidean division and cyclic half-interval residuals.

import Mathlib

theorem PvsNP.variable_binary_multiplier_requires_exponential_prefix_width (k : ℕ) {State : Type} [Fintype State]
    (prefixState : Fin (2 * 2 ^ k) → State)
    (suffix : State → Fin (2 * 2 ^ k) → Bool)
    (correct : ∀ p q : Fin (2 * 2 ^ k), suffix (prefixState p) q =
      ((2 * 2 ^ k + 1) * ((2 * 2 ^ k) * p.val + q.val)).testBit (k + (k + 1))) :
    2 * 2 ^ k ≤ Fintype.card State := by
  sorry
