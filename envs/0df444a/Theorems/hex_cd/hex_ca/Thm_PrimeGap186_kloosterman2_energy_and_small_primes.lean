-- Prove2me | Theorems.hex_cd.hex_ca.Thm_PrimeGap186_kloosterman2_energy_and_small_primes
-- name    : PrimeGap186.kloosterman2_energy_and_small_primes
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:07:18.953031+00:00
-- url     : https://prove2.me/theorems/cdca5d66-bd6c-5bb6-9637-306193f73a32
-- title:
--   Rank-two Kloosterman correlation via the second moment
-- statement:
--   For nonzero $A,B$ in the prime field, the absolute value of the sum of $K_p(A/t)K_p(B/(t+1))$ over $t$ other than $0,-1$ is at most $p(p-1)$. For $p<67$ this gives the required bound $8p\sqrt{p}$.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman2_correlation_bound, https://prove2.me/theorems/407ba2c0-26f7-5e06-a775-067b76233ef1 . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman2_energy_and_small_primes (p : ℕ) [Fact p.Prime] (A B : ZMod p) (hA : A ≠ 0) (hB : B ≠ 0) :
    ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
      (p : ℝ) * (p - 1 : ℝ) ∧
    (p ≤ 66 → ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
        8 * (p : ℝ) * Real.sqrt (p : ℝ)) := by sorry

end PrimeGap186
