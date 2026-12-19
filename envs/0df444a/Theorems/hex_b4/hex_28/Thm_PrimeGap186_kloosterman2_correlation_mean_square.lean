-- Prove2me | Theorems.hex_b4.hex_28.Thm_PrimeGap186_kloosterman2_correlation_mean_square
-- name    : PrimeGap186.kloosterman2_correlation_mean_square
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:09:18.07776+00:00
-- url     : https://prove2.me/theorems/b428b878-ebbd-5300-a03c-a7fd276ab5b8
-- title:
--   Mean square of the rank-two Kloosterman correlation
-- statement:
--   For prime $p$ and fixed nonzero $B$, write $C(A,B)$ for the sum of $K_p(A/t)K_p(B/(t+1))$ over $t$ outside $0,-1$. Then $\sum_{A\in\mathbb F_p}|C(A,B)|^2\le p^3(p-1)$, including $A=0$.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman2_correlation_bound, https://prove2.me/theorems/407ba2c0-26f7-5e06-a775-067b76233ef1 . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman2_correlation_mean_square (p : ℕ) [Fact p.Prime] (B : ZMod p) (hB : B ≠ 0) :
    ∑ A : ZMod p, ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
        unnormalizedKloosterman2 p (A / t) *
          unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ^ 2 ≤
        (p : ℝ) ^ 3 * (p - 1 : ℝ) := by sorry

end PrimeGap186
