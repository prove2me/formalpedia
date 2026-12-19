-- Prove2me | Theorems.hex_58.hex_a3.Thm_PrimeGap186_kloosterman3_through_37
-- name    : PrimeGap186.kloosterman3_through_37
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:30:38.744739+00:00
-- url     : https://prove2.me/theorems/58a352a6-d188-5de1-9c65-6cd16a9fd189
-- title:
--   Rank-three Kloosterman bound through 37 via fourth moments
-- statement:
--   For any prime $p\le 37$ and any nonzero $c$ in the prime field, the normalized rank-three Kloosterman sum in PrimeGaps186Defs has absolute value at most three.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman3_bound, https://prove2.me/theorems/b7f1738e-6344-59ab-8b9e-514c3ce4557a . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman3_through_37 (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (hc : c ≠ 0) (hp : p ≤ 37) : ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ) := by sorry

end PrimeGap186
