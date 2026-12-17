-- Prove2me | Theorems.hex_62.hex_26.Thm_JuntaBounds_exact_upper
-- name    : JuntaBounds.exact_upper
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:34:40.047849+00:00
-- url     : https://prove2.me/theorems/6226aa16-e6af-5679-a15c-a331bd94bb22
-- title:
--   EXACT · Intersection-free dual adversary upper bound
-- statement:
--   For all $1\le\ell\le k/2$ and $n\ge k$, construct an intersection-free feasible family of cost at most $C(\ell^{1/4}+\sqrt{k/\ell})$ for a universal positive $C$. The construction must solve the equalities for all distinct supports.
-- source:
--   An Intersection-Free Dual Adversary Upper Bound for Learning EXACTℓ Juntas (exact_proof-8.pdf), Theorem 1.1

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.exact_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ k l n : ℕ, 1 ≤ l → 2*l ≤ k → k ≤ n →
      ∃ X : Family n k, intersectionFree X ∧ feasible l X ∧
        DualCostAtMost X (C * exactRate k l) := by sorry
