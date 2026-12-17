-- Prove2me | Theorems.hex_c9.hex_60.Thm_JuntaBounds_fourth_root
-- name    : JuntaBounds.fourth_root
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:35:31.729601+00:00
-- url     : https://prove2.me/theorems/c960afa4-bcd3-52f3-8dbd-43a1be6492ae
-- title:
--   EXACT lower · Fourth-root term
-- statement:
--   For fixed $1\le\ell\le k/2$, the normalized adversary value is at least a universal constant times $\ell^{1/4}$ for all sufficiently large dimensions.
-- source:
--   A Tight Adversary Lower Bound for Learning EXACTℓ Junta (exact_proof-9.pdf), §1

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.fourth_root :
    ∃ c : ℝ, 0 < c ∧ ∀ k l : ℕ, 1 ≤ l → 2*l ≤ k →
      ∃ N : ℕ, k ≤ N ∧ ∀ n : ℕ, N ≤ n →
        certifies (exactAnswer (n:=n) (k:=k) l) (c * Real.sqrt (Real.sqrt l)) := by sorry
