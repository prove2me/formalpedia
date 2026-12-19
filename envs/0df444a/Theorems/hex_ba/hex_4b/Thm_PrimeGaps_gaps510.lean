-- Prove2me | Theorems.hex_ba.hex_4b.Thm_PrimeGaps_gaps510
-- name    : PrimeGaps.gaps510
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:23.092161+00:00
-- url     : https://prove2.me/theorems/ba4be872-00ef-5b31-99b6-4d5e667db806
-- title:
--   Recurrent preceding-gap list of 85 candidates
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. Assume $L(50)$. For every positive integer $a$, there exists an integer j between 1 and 85 inclusive for which 6aj belongs to the preceding-gap set.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=2 — Adnan Ahmad, Theorem 3, 510 list

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.gaps510 : ∀ {a : ℕ}, PrimeGaps.DHL 50 → 0 < a → ∃ j, 1 ≤ j ∧ j ≤ 85 ∧ PrimeGaps.PreGap (6 * a * j) := by sorry
