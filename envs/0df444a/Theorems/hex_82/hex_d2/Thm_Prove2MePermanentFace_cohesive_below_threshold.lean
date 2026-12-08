-- Prove2me | Theorems.hex_82.hex_d2.Thm_Prove2MePermanentFace_cohesive_below_threshold
-- name    : Prove2MePermanentFace.cohesive_below_threshold
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:56:30.768382+00:00
-- url     : https://prove2.me/theorems/82d28d2c-01d9-5123-8202-298491c5da0e
-- title:
--   Full-support minimizer below the threshold
-- statement:
--   For positive m and n > 1 with n < m + √m, there is a minimizing doubly stochastic matrix on the specified face that is strictly positive at every supported position. [Original source](https://cs.du.edu/~mathfiles/preprints/nsm-math-preprint-1022.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/pula-song-wanless/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/pula-song-wanless/review-sign-matrices.md)
-- source:
--   Pula–Song–Wanless, Minimum permanents on two faces of the polytope of doubly stochastic matrices, Conjecture 2.1, https://cs.du.edu/~mathfiles/preprints/nsm-math-preprint-1022.pdf

import Definitions.hex_1b.hex_1e.Def_Prove2MePermanentFace

open Prove2MePermanentFace

open scoped BigOperators

theorem Prove2MePermanentFace.cohesive_below_threshold (m n : ℕ) (hm : 0 < m) (hn : 1 < n)
    (hthreshold : (n : ℝ) < (m : ℝ) + Real.sqrt m) :
    ∃ A, Face m n A ∧ (∀ i j, Allowed n i j → 0 < A i j) ∧
      ∀ B, Face m n B → Matrix.permanent A ≤ Matrix.permanent B := by sorry
