-- Prove2me | Theorems.hex_4d.hex_6c.Thm_JuntaBounds_harmonic_threshold
-- name    : JuntaBounds.harmonic_threshold
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:37:13.552555+00:00
-- url     : https://prove2.me/theorems/4d6cb331-51a1-54ae-98d9-e5ef90b844a0
-- title:
--   Threshold lower · Harmonic term
-- statement:
--   Every successful threshold learner needs $\Omega(\log(k+1))$ queries for $n\ge 2k$, uniformly across all nontrivial thresholds.
-- source:
--   Tight Quantum Query Bounds for Learning Threshold Juntas of Known Size (November 2026), §8.2, Eq. (44)

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.harmonic_threshold :
    ∃ c : ℝ, 0 < c ∧ ∀ k l n T : ℕ, 1 ≤ l → l ≤ k → 2*k ≤ n →
      learns n k l T → c * Real.log ((k:ℝ)+1) ≤ (T:ℝ) := by sorry
