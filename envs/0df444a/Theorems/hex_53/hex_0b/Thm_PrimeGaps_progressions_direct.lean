-- Prove2me | Theorems.hex_53.hex_0b.Thm_PrimeGaps_progressions_direct
-- name    : PrimeGaps.progressions_direct
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:18.437278+00:00
-- url     : https://prove2.me/theorems/530b85a4-d39c-5ef9-92ce-7c4f6a4d0d5f
-- title:
--   Arbitrarily long arithmetic progressions of qualifying gap sizes
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. Assuming $L(50)$, for each natural $k$ there are positive $a,d$ with $a+id\in P_-\cap6\mathbf N$ for all $0\le i<k$.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=4 — Adnan Ahmad, Corollary 7

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.progressions_direct : PrimeGaps.DHL 50 → ∀ (k : ℕ), ∃ a d, 0 < a ∧ 0 < d ∧ ∀ i < k, 6 ∣ a + i * d ∧ PrimeGaps.PreGap (a + i * d) := by sorry
