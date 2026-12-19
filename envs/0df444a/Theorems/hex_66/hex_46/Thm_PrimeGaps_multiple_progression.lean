-- Prove2me | Theorems.hex_66.hex_46.Thm_PrimeGaps_multiple_progression
-- name    : PrimeGaps.multiple_progression
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:32.770047+00:00
-- url     : https://prove2.me/theorems/66460e50-c37c-5330-8f2b-9c532639c291
-- title:
--   Initial multiples in the recurrent preceding-gap set
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. Assume $L(50)$. For every natural $k$, there is a positive multiple $D$ of 6 such that $jD\in P_-$ for every $1\le j\le k$.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=4 — Adnan Ahmad, Corollary 7, strengthened by the Lean companion

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.multiple_progression : PrimeGaps.DHL 50 → ∀ (k : ℕ), ∃ D, 0 < D ∧ 6 ∣ D ∧ ∀ (j : ℕ), 1 ≤ j → j ≤ k → PrimeGaps.PreGap (j * D) := by sorry
