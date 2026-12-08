-- Prove2me | Theorems.hex_9c.hex_10.Thm_Prove2MeKovalevHardyDuality_uniform_diagonal_violation
-- name    : Prove2MeKovalevHardyDuality.uniform_diagonal_violation
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:46:25.787116+00:00
-- url     : https://prove2.me/theorems/9c10f21d-16c8-5dbc-bbf9-47aebcd27f30
-- title:
--   A strict lower-bound violation at every sufficiently large order
-- statement:
--   For every n≥500001 there is a diagonal matrix with strictly positive diagonal entries for which the normalized-trace dual of its spherical H¹ norm is strictly smaller than the stated constant times its spherical H⁴ norm. [Original source](https://arxiv.org/abs/2607.17373) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/kovalev-hardy-duality/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/kovalev-hardy-duality/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/kovalev-hardy-duality/FORMALIZATION.md)
-- source:
--   Leonid V. Kovalev, Hardy-type norms of matrices, Conjecture 6.1, printed page 9, https://arxiv.org/abs/2607.17373

import Definitions.hex_9b.hex_66.Def_Prove2MeKovalevHardyDuality

open Prove2MeKovalevHardyDuality

open scoped BigOperators

theorem Prove2MeKovalevHardyDuality.uniform_diagonal_violation (n : ℕ) (_hn : 500001 ≤ n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      dualHone (Matrix.diagonal a) < sourceConstant n * hardy 4 (Matrix.diagonal a) := by sorry
