-- Prove2me | Theorems.hex_d6.hex_ac.Thm_PrimeGaps_gaps348
-- name    : PrimeGaps.gaps348
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:25.604579+00:00
-- url     : https://prove2.me/theorems/d6ac8a08-496c-529d-b4f0-1c36e9537417
-- title:
--   Recurrent preceding-gap list of 58 candidates
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. Assume $L(37)$. For every positive integer $a$, there exists an integer j between 1 and 58 inclusive for which 6aj belongs to the preceding-gap set.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=5 — Adnan Ahmad, Remark following Theorem 3

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.gaps348 : ∀ {a : ℕ}, PrimeGaps.DHL 37 → 0 < a → ∃ j, 1 ≤ j ∧ j ≤ 58 ∧ PrimeGaps.PreGap (6 * a * j) := by sorry
