-- Prove2me | Theorems.hex_cb.hex_3e.Thm_JuntaBounds_threshold_upper
-- name    : JuntaBounds.threshold_upper
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:37:03.346145+00:00
-- url     : https://prove2.me/theorems/cb3e8b9d-8f0e-5670-8ddf-e911ae0874ed
-- title:
--   Threshold · Upper bound in every admissible dimension
-- statement:
--   Assume $1\le\ell\le k\le n$. There is a bounded-error quantum algorithm recovering every hidden support of size $k$ using at most $C(\log(k+1)+k/\sqrt{\ell(k-\ell+1)})$ reversible queries. The circuit may depend on all three parameters. The constant is universal.
-- source:
--   Tight Quantum Query Bounds for Learning Threshold Juntas of Known Size (November 2026), Theorem 1.1, Eq. (2)

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.threshold_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ k l n : ℕ, 1 ≤ l → l ≤ k → k ≤ n →
      ∃ T : ℕ, learns n k l T ∧ (T:ℝ) ≤ C * thresholdRate k l := by sorry
