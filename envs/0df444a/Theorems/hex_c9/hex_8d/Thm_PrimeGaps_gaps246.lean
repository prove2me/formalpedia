-- Prove2me | Theorems.hex_c9.hex_8d.Thm_PrimeGaps_gaps246
-- name    : PrimeGaps.gaps246
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:54:49.315661+00:00
-- url     : https://prove2.me/theorems/c98d54a1-3532-5300-82e1-2667ab842928
-- title:
--   Recurrent preceding-gap list of 123 candidates
-- statement:
--   Let $P_-$ consist of positive gaps $d$ for which every $M\in\mathbf N$ admits consecutive primes $a<b<c$ with $b-a>M$ and $c-b=d$. Write $L(k)$ for the common-leading-coefficient sieve assertion: for any $k$ distinct integral affine forms $Qt+b+h$, $Q>0$, with no fixed prime divisor, at least two are prime for arbitrarily large integral $t$. Assume $L(50)$. For every positive integer $a$, there exists an integer j between 1 and 123 inclusive for which 2aj belongs to the preceding-gap set.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=2 — Adnan Ahmad, Theorem 3, 246 list

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.gaps246 : ∀ {a : ℕ}, PrimeGaps.DHL 50 → 0 < a → ∃ j, 1 ≤ j ∧ j ≤ 123 ∧ PrimeGaps.PreGap (2 * a * j) := by sorry
