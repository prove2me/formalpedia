-- Prove2me | Theorems.hex_98.hex_6c.Thm_Sublemma_OEIS_oeis_a318510
-- name    : Sublemma.OEIS.oeis_a318510
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:37.358038+00:00
-- url     : https://prove2.me/theorems/986cca3f-9509-5b31-b2f7-1331f70fbe46
-- title:
--   OEIS A318510: the sequence preserves the 2-adic valuation of n
-- statement:
--   # OEIS A318510: the sequence preserves the 2-adic valuation of n
--
--   Source: https://oeis.org/A318510
--   Credit: @kristianstoyl
--
--   A318510 (Antti Karttunen; offset 1): "Completely multiplicative with a(prime(k)) = A002487(prime(k+1))."
--   Its comment:
--
--   > Provided that the conjecture given in A261179 holds, then for all n >= 1, A007814(a(n)) = A007814(n),
--   > i.e., then the sequence preserves the 2-adic valuation of n.
--
--   A002487 is Stern's diatomic series, A007814(n) is the 2-adic valuation of n, and A261179(n) =
--   A002487(prime(n)). A261179 does not list a conjecture any more; the property that the comment
--   needs is that all terms of A261179 except a(2) = 2 are odd, and A261179 now records this as a fact
--   ("Apart from a(2) = A002487(3) = 2, all other terms are odd because A002487(n) is even if and only
--   if n is a multiple of 3", Antti Karttunen, Dec 02 2025; this reading of the reference is ours).
--   The statement formalised here is the conclusion itself, without any hypothesis:
--   for all n >= 1, A007814(a(n)) = A007814(n).
--
--   ## Conventions
--
--   * `stern` is A002487: s(0) = 0, s(1) = 1, s(2m) = s(m), s(2m+1) = s(m) + s(m+1).
--   * `nextPrime p` is the least prime greater than `p`; for `p = prime(k)` this is `prime(k+1)` (the
--     PARI program of the entry uses `prime(1+primepi(p))`, the Python program `nextprime(p)`).
--   * `a n` is the completely multiplicative function with `a(p) = stern (nextPrime p)` at primes:
--     the product over the prime factors `p` of `n` of `stern (nextPrime p) ^ v_p(n)`; `a 1 = 1`.
--   * A007814 is `padicValNat 2`. The statement is for all `n ≥ 1`, the offset of the entry.
--
--   ## Checks
--
--   `#eval` of `a 1, ..., a 88` with exactly these definitions reproduces all 88 listed terms of A318510
--   (1, 2, 3, 4, 3, 6, 5, 8, 9, 6, 5, 12, ..., 21, 18, 15, 40), and `stern 0, ..., stern 39` reproduces
--   the start of A002487 (0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3, 4, ...).
-- source:
--   https://oeis.org/A318510

import Mathlib
import Definitions.hex_d9.hex_ae.Def_Sublemma_Rem_oeis_a318510

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a318510 : ∀ n : ℕ, 1 ≤ n → padicValNat 2 (a n) = padicValNat 2 n := by sorry
end Sublemma.OEIS
