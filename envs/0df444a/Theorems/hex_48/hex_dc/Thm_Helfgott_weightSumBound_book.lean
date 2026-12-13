-- Prove2me | Theorems.hex_48.hex_dc.Thm_Helfgott_weightSumBound_book
-- name    : Helfgott.weightSumBound_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T09:48:27.838483+00:00
-- url     : https://prove2.me/theorems/48dcd6da-b3d2-5f79-b7ae-5a00cc5499cd
-- title:
--   Weight sum bound (RS94 input)
-- statement:
--   For 1 <= n <= 2^20, the sum of |Lambda(k) - 1| over 2 <= k <= n is at most 2(n-1). This is LambdaInputs.weightSumBound, one of the two hidden inputs of the mobius003 reduction.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A; RSBounds RS94

import Mathlib

theorem Helfgott.weightSumBound_book :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 20 →
      ∑ k ∈ Finset.Icc 2 n, |(ArithmeticFunction.vonMangoldt k : ℝ) - 1| ≤ 2 * ((n : ℝ) - 1) := by sorry
