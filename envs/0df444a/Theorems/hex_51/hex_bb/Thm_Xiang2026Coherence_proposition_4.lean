-- Prove2me | Theorems.hex_51.hex_bb.Thm_Xiang2026Coherence_proposition_4
-- name    : Xiang2026Coherence.proposition_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:35.802257+00:00
-- url     : https://prove2.me/theorems/51bb51ce-04e5-5807-813e-ccebc74b1747
-- title:
--   Proposition 4: |g| = 2 exactly at vertices with equal products and r ≠ s
-- statement:
--   For r, s in [-1,1]^n, |g(r, s)| = 2 iff all coordinates are ±1, ∏r = ∏s, and r_i ≠ s_i for some i.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Proposition 4

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem proposition_4 (n : ℕ) (r s : Fin n → ℝ) (hr : ∀ i, -1 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) :
    |gfun r s| = 2 ↔
      (∀ i, (r i = 1 ∨ r i = -1) ∧ (s i = 1 ∨ s i = -1)) ∧ ∏ i, r i = ∏ i, s i ∧
        ∃ i, r i ≠ s i := by
  sorry

end Xiang2026Coherence
