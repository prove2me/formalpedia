-- Prove2me | Theorems.hex_ba.hex_9f.Thm_Sublemma_OEIS_oeis_a339607
-- name    : Sublemma.OEIS.oeis_a339607
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:38.365901+00:00
-- url     : https://prove2.me/theorems/ba9f38e0-3454-5aa8-934d-e4631d6929d5
-- title:
--   OEIS A339607: least unused number containing the binary weight of the previous term
-- statement:
--   # OEIS A339607: least unused number containing the binary weight of the previous term
--
--   Source: https://oeis.org/A339607
--   Credit: Sudharsan Rajendiran
--
--   A339607 is defined by `a(1) = 1`, and for `n ≥ 2`, `a(n)` is the least `m` not already in the
--   sequence that contains the binary expansion of the binary weight of `a(n-1)` anywhere within its own
--   binary expansion (offset 1). The entry states the conjecture that the sequence is a permutation of
--   the natural numbers (a comment by Michael S. Branicky sketches why this holds). We state that `a`
--   is a bijection from the positive integers onto the positive integers: it is injective on `n ≥ 1`,
--   and every `k ≥ 1` equals some `a(n)` with `n ≥ 1`.
--
--   Conventions: the binary weight of `k` is the sum of its binary digits `(Nat.digits 2 k).sum`.
--   Containment of binary expansions is `List.IsInfix` of the little-endian digit lists
--   `Nat.digits 2`, which is equivalent to containment of the usual big-endian strings (reverse both).
--   `terms n` is the list `[a(1), ..., a(n+1)]`, each new term being the least `m > 0` not in the
--   list with the required property (such `m` always exist, so `sInf` is the least one).
-- source:
--   https://oeis.org/A339607

import Mathlib
import Definitions.hex_66.hex_a4.Def_Sublemma_Rem_oeis_a339607

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a339607 :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k) := by sorry
end Sublemma.OEIS
