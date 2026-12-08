-- Prove2me | Theorems.hex_54.hex_84.Thm_Prove2MePermanentFace_threshold_unique_minimizer
-- name    : Prove2MePermanentFace.threshold_unique_minimizer
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:55:00.212755+00:00
-- url     : https://prove2.me/theorems/5484e3ff-9a32-5d42-9bec-a709560e3f9e
-- title:
--   Unique permanent minimizer at and above the threshold
-- statement:
--   For positive m and n > 1 with n ≥ m + √m, the displayed block matrix lies on the doubly stochastic face with top-left diagonal support and all other positions allowed. It uniquely minimizes the permanent there and has the stated factorial permanent. [Original source](https://cs.du.edu/~mathfiles/preprints/nsm-math-preprint-1022.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/pula-song-wanless/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/pula-song-wanless/review-sign-matrices.md)
-- source:
--   Pula–Song–Wanless, Minimum permanents on two faces of the polytope of doubly stochastic matrices, Conjecture 2.1, https://cs.du.edu/~mathfiles/preprints/nsm-math-preprint-1022.pdf

import Definitions.hex_1b.hex_1e.Def_Prove2MePermanentFace

open Prove2MePermanentFace

open scoped BigOperators

theorem Prove2MePermanentFace.threshold_unique_minimizer (m n : ℕ) (hm : 0 < m) (hn : 1 < n)
    (hthreshold : (m : ℝ) + Real.sqrt m ≤ n) :
    let A₀ := boundaryMinimizer m n
    Face m n A₀ ∧
    Matrix.permanent A₀ =
      ((n.factorial : ℝ) * m.factorial * ((n : ℝ)-m)^(n-m)) /
        ((n-m).factorial * (n : ℝ)^(n+m)) ∧
    ∀ A, Face m n A → Matrix.permanent A₀ ≤ Matrix.permanent A ∧
      (Matrix.permanent A₀ = Matrix.permanent A → A = A₀) := by sorry
