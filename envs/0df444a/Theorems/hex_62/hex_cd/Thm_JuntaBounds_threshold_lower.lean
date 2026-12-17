-- Prove2me | Theorems.hex_62.hex_cd.Thm_JuntaBounds_threshold_lower
-- name    : JuntaBounds.threshold_lower
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:37:34.748522+00:00
-- url     : https://prove2.me/theorems/62cd7202-24c3-5b3f-9888-4a53f41b15bc
-- title:
--   Threshold · Matching finite-dimensional lower bound
-- statement:
--   For $1\le\ell\le k$ and $n\ge 2k$, every circuit recovering each support with probability at least $2/3$ uses at least $c(\log(k+1)+k/\sqrt{\ell(k-\ell+1)})$ queries. One positive constant works in every such dimension.
-- source:
--   Tight Quantum Query Bounds for Learning Threshold Juntas of Known Size (November 2026), Theorem 1.1, Eq. (3)

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.threshold_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ k l n T : ℕ, 1 ≤ l → l ≤ k → 2*k ≤ n →
      learns n k l T → c * thresholdRate k l ≤ (T:ℝ) := by sorry
