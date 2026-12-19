-- Prove2me | Theorems.hex_71.hex_32.Thm_PrimeGap186_kloosterman2_correlation_exception_count
-- name    : PrimeGap186.kloosterman2_correlation_exception_count
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:09:50.443051+00:00
-- url     : https://prove2.me/theorems/7132f507-ad94-5e5f-822e-7f32ac9822ca
-- title:
--   Fewer than a 64th of parameters can fail the rank-two correlation bound
-- statement:
--   Fix a prime $p$ and a nonzero parameter $B$. For any set $E$ of parameters $A$ for which the absolute correlation exceeds $8p\sqrt p$, one has $64|E|<p-1$. This even allows $A=0$ in $E$. Hence for each $B$ strictly more than $63/64$ of nonzero $A$ satisfy the mission inequality.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman2_correlation_bound, https://prove2.me/theorems/407ba2c0-26f7-5e06-a775-067b76233ef1 . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman2_correlation_exception_count (p : ℕ) [Fact p.Prime]
    (B : ZMod p) (hB : B ≠ 0) (bad : Finset (ZMod p))
    (hbad : ∀ A ∈ bad, 8 * (p : ℝ) * Real.sqrt (p : ℝ) <
      ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖) :
    64 * bad.card < p - 1 := by sorry

end PrimeGap186
