-- Prove2me | Theorems.hex_bc.hex_eb.Thm_Sublemma_OEIS_oeis_a318509
-- name    : Sublemma.OEIS.oeis_a318509
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:37.355727+00:00
-- url     : https://prove2.me/theorems/bceb4de4-d7b7-5f60-b061-19910548459a
-- title:
--   OEIS A318509: the 2-adic valuation of the completely multiplicative Stern sequence
-- statement:
--   # OEIS A318509: the 2-adic valuation of the completely multiplicative Stern sequence
--
--   Source: https://oeis.org/A318509
--
--   A318509 is "completely multiplicative with a(p) = A002487(p)", where A002487 is Stern's diatomic
--   sequence.
--
--   Conjecture (comment in A318509): "Provided that the conjecture given in A261179 holds, then for
--   all n >= 1, A007814(a(n)) = A007949(n)."
--
--   Conventions.
--   * `stern` is A002487 (`stern 0 = 0`, `stern 1 = 1`, `stern (2n) = stern n`,
--     `stern (2n+1) = stern n + stern (n+1)`), with the same definition as in the merged statement
--     `oeis-a002487`. Its first 20 values 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3, 4, 1, 5, 4, 7
--     were checked with `#eval`.
--   * `a n` is the product of `stern p` over the prime factors `p` of `n` counted with multiplicity
--     (offset 1, `a 1 = 1`). It reproduces the 34 DATA terms 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3,
--     6, 1, 5, 4, 7, 3, 6, 5, 7, 2, 9, 5, 8, 3, 7, 6, 5, 1, 10, 5 (checked with `#eval`).
--   * A007814 is the 2-adic valuation and A007949 the 3-adic valuation (`padicValNat`).
--   * The hypothesis. A261179 is `A002487(prime(n))`. Its current text no longer contains a conjecture:
--     the relevant comment (Antti Karttunen, Dec 02 2025) now reads "Apart from a(2) = A002487(3) = 2,
--     all other terms are odd because A002487(n) is even if and only if n is a multiple of 3", i.e.
--     the property that the sentence in A318509 relies on is recorded there as a fact. The statement
--     below is therefore the conclusion without the hypothesis, which is stronger than the conditional
--     sentence quoted above.
--
--   Credit: @kristianstoyl
-- source:
--   https://oeis.org/A318509

import Mathlib
import Definitions.hex_22.hex_b9.Def_Sublemma_Rem_oeis_a318509

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a318509 : ∀ n : ℕ, 1 ≤ n → padicValNat 2 (a n) = padicValNat 3 n := by sorry
end Sublemma.OEIS
