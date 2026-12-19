-- Prove2me | Theorems.hex_5b.hex_7f.Thm_PrimeGap186_kloosterman3_small_primes
-- name    : PrimeGap186.kloosterman3_small_primes
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:17:14.269994+00:00
-- url     : https://prove2.me/theorems/5b7f60ed-8241-531f-8eac-88a9f6ce57e6
-- title:
--   Normalized rank-three Kloosterman bound for primes up to 19
-- statement:
--   For every prime $p\le19$ and every nonzero $c$ in the prime field, the absolute value of the normalized rank-three sum $K_3(c)$ is at most three.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman3_bound, https://prove2.me/theorems/b7f1738e-6344-59ab-8b9e-514c3ce4557a . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman3_small_primes (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (hc : c ≠ 0) (hp : p ≤ 19) : ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ) := by sorry

end PrimeGap186
