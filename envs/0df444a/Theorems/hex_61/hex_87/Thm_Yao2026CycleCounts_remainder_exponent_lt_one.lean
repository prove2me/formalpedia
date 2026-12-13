-- Prove2me | Theorems.hex_61.hex_87.Thm_Yao2026CycleCounts_remainder_exponent_lt_one
-- name    : Yao2026CycleCounts.remainder_exponent_lt_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:04.340401+00:00
-- url     : https://prove2.me/theorems/6187475c-a67d-5a19-9479-e5d5954845b8
-- title:
--   Theorem 2.4(i) proof: the remainder exponents add to less than 1
-- statement:
--   With beta > 0, k beta > 1 and 2 <= s <= k-2, (1 - s beta)_+ + (1 - (k-s) beta)_+ < 1.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 3, proof of Theorem 2.4(i)

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem remainder_exponent_lt_one {β : ℝ} (hβ : 0 < β) {k s : ℕ} (hkβ : 1 < k * β)
    (hs : 2 ≤ s) (hsk : s + 2 ≤ k) :
    max (1 - s * β) 0 + max (1 - ((k : ℝ) - s) * β) 0 < 1 := by
  sorry

end Yao2026CycleCounts
