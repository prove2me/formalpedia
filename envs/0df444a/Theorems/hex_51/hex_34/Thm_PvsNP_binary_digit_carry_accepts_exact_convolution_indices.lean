-- Prove2me | Theorems.hex_51.hex_34.Thm_PvsNP_binary_digit_carry_accepts_exact_convolution_indices
-- name    : PvsNP.binary_digit_carry_accepts_exact_convolution_indices
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:21:39.829837+00:00
-- url     : https://prove2.me/theorems/5134bd3c-1afe-5edf-b3cb-aa15f030fdd2
-- title:
--   Binary carry acceptance selects the exact Cauchy coefficient indices
-- statement:
--   For three equal-length binary words in least-significant-digit-first order, read the words synchronously with an addition carry that starts at zero. Require the output digit at each position to agree and the last carry to be zero. The checker accepts exactly when the two decoded input indices sum to the decoded output index.
-- source:
--   Numeric-address convolution in weighted digit programs. For regular sequence convolution see Allouche and Shallit, https://doi.org/10.1016/0304-3975(92)99900-D.

import Mathlib

theorem PvsNP.binary_digit_carry_accepts_exact_convolution_indices (left right target : List Bool) (leftLength : left.length = target.length)
    (rightLength : right.length = target.length) :
    let digit := fun b : Bool => if b then (1 : ℕ) else 0
    let value := fun word : List Bool => word.foldr (fun b n => digit b + 2 * n) 0
    let layer := fun (abc : Bool × Bool × Bool) (resume : Bool → Bool) (carry : Bool) =>
      let n := digit abc.1 + digit abc.2.1 + digit carry
      (n % 2 == digit abc.2.2) && resume (decide (2 ≤ n))
    (((left.zip (right.zip target)).foldr layer (fun carry => !carry)) false = true) ↔
      value left + value right = value target := by sorry
