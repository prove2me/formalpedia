-- Prove2me | Theorems.hex_ce.hex_74.Thm_PrimeGaps_PreGap_series
-- name    : PrimeGaps.PreGap.series
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:18.524239+00:00
-- url     : https://prove2.me/theorems/ce7437ba-5ced-5d31-b634-e2ed51ea55be
-- title:
--   An unbounded preceding-gap residue class
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. If $d\in P_-$, there is a fixed residue class $u$ modulo 6 containing arbitrarily large preceding gaps associated with $d$. For $d$ congruent to 0, 2, or 4 modulo 6, the allowed residues for $u$ are respectively $\{0,2,4\}$, $\{0,4\}$, or $\{0,2\}$.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=4 — Adnan Ahmad, Preceding-gap residues before Corollary 7

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.PreGap.series : ∀ {d : ℕ},
  PrimeGaps.PreGap d →
    ∃ u,
      PrimeGaps.Allowed d u ∧
        ∀ (M : ℕ),
          ∃ a b c, PrimeGaps.NextPrime a b ∧ PrimeGaps.NextPrime b c ∧ ↑M < b - a ∧ c - b = ↑d ∧ (b - a).toNat % 6 = u := by sorry
