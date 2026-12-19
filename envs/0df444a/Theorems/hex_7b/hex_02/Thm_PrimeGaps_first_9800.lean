-- Prove2me | Theorems.hex_7b.hex_02.Thm_PrimeGaps_first_9800
-- name    : PrimeGaps.first_9800
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:18.924482+00:00
-- url     : https://prove2.me/theorems/7b02acae-1880-58e5-bbc8-48867d061db3
-- title:
--   At least 100 qualifying gap sizes among the first 9800 multiples of six
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. Assuming $L(50)$, at least 100 distinct $m$ with $1\le m\le9800$ satisfy $6m\in P_-$.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=4 — Adnan Ahmad, Corollary 7, finite example

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.first_9800 : PrimeGaps.DHL 50 → 100 ≤ (PrimeGaps.window (PrimeGaps.scaled PrimeGaps.PreGap 6) 0 9800).card := by sorry
