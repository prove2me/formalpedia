-- Prove2me | Theorems.hex_b7.hex_f1.Thm_PrimeGap186_kloosterman3_bound
-- name    : PrimeGap186.kloosterman3_bound
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-11T10:57:29.52623+00:00
-- url     : https://prove2.me/theorems/b7f1738e-6344-59ab-8b9e-514c3ce4557a
-- title:
--   Rank-three hyper-Kloosterman bound
-- statement:
--   For every prime $p$ and every nonzero $c \in \mathbb{F}_p$, the normalized rank-three hyper-Kloosterman sum satisfies $\|\mathrm{Kl}_3(p,c)/p\| \le 3$. This is Theorem 4.1.1(1)-(2) of N. Katz, 'Gauss Sums, Kloosterman Sums, and Monodromy Groups' (Annals of Math. Studies 116, 1988), p. 49: with $n=3$, trivial characters and $b_i=1$, rank 3 and weight 2 give the raw bound $3p$, and normalization divides by $p$. Establishing this input unconditionally removes the first of the three hypotheses on which the $H_1 \le 186$ result currently depends.
-- source:
--   Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, AMS (1988), Theorem 4.1.1(1)-(2), p. 49; https://web.math.princeton.edu/~nmk/Katz-GKM.pdf#page=29

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman3_bound :
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
    c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ) := by sorry

end PrimeGap186
