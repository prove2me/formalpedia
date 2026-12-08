-- Prove2me | Theorems.hex_73.hex_26.Thm_Prove2MeLipschitzClustering_linear_retraction
-- name    : Prove2MeLipschitzClustering.linear_retraction
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:53:50.765598+00:00
-- url     : https://prove2.me/theorems/732611e8-44ed-5ac5-9fff-486e93a0b7bc
-- title:
--   Simultaneous linear bound for all target sizes
-- statement:
--   In any real normed space, complete or incomplete, for each 1 ≤ k < n there is a retraction from nonempty sets of cardinality at most n to those of cardinality at most k. Its Hausdorff Lipschitz constant is at most 2+32(n−1), and each output is contained in the convex hull of its input. [Original source](https://arxiv.org/html/2610.31555v1#S6) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/kovalev-lipschitz-clustering/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/kovalev-lipschitz-clustering/AUDIT.md)
-- source:
--   Leonid V. Kovalev, Lipschitz clustering in normed spaces and barycentric spaces, Questions 6.5 and 6.6, https://arxiv.org/html/2610.31555v1#S6

import Definitions.hex_07.hex_0f.Def_Prove2MeLipschitzClustering

open Prove2MeLipschitzClustering

open scoped BigOperators

theorem Prove2MeLipschitzClustering.linear_retraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ r : FiniteCluster E n → FiniteCluster E k,
      (∀ A, A.val.card ≤ k → (r A).val = A.val) ∧
      (∀ A, ((r A).val : Set E) ⊆ convexHull ℝ (A.val : Set E)) ∧
      ∀ A B, Metric.hausdorffDist ((r A).val : Set E) ((r B).val : Set E) ≤
        (2 + 32 * ((n : ℝ)-1)) * Metric.hausdorffDist (A.val : Set E) (B.val : Set E) := by sorry
