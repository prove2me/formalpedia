-- Prove2me | Theorems.hex_4d.hex_04.Thm_Sublemma_OEIS_oeis_a318712
-- name    : Sublemma.OEIS.oeis_a318712
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:37.281213+00:00
-- url     : https://prove2.me/theorems/4d04746f-a820-505f-88d9-8a5f2fa74004
-- title:
--   A318712: Numbers k for which a riffle shuffle permutation with two or more packets permutes
-- statement:
--   # A318712: Numbers k for which a riffle shuffle permutation with two or more packets permutes
--   all except the first and the last of the k cards.
--
--   Source: https://oeis.org/A318712
--   Conjecture (formula section of the entry): "Apparently a(n) = A225184(n+1) + 1."
--   A225184: "Primes p with a primitive root that divides p+1."
--
--   Formalization notes.
--   * Cards are indexed from 0 (the entry's card r is position r - 1 here). A deck of k = m * s
--     cards is cut into m packets of s cards; position x lies in packet x / s at place x % s.
--     The shuffle stacks the cards with the lowest place of each packet in packet order, so the
--     card at position x moves to position (x % s) * m + x / s, as in the entry's comment
--     ((p,q) becomes the card number (q-1)*m + p). `shuffle m s` is this map.
--   * "Two or more packets" and, as in the entry's MATLAB program, a proper divisor: m is a
--     divisor of k with 2 <= m < k. The first and last cards are always fixed; following the
--     entry's comment and program, k is a term when the cycle of the second card (position 1)
--     has exactly k - 2 elements, i.e. it is the only nontrivial orbit and contains all the
--     other k - 2 cards. `isTerm k` says this.
--   * `isA225184 p`: p is prime and some divisor r of p + 1 has multiplicative order exactly
--     p - 1 modulo p (r^(p-1) = 1 mod p and r^t is not 1 mod p for 1 <= t < p - 1), as in the
--     PARI program of A225184 (znorder(Mod(r,p)) == eulerphi(p)). This gives 2, 3, 5, 11, ...
--   * Both entries have offset 1. Since it is not known whether these sequences are infinite,
--     "a(n) = A225184(n+1) + 1" is stated as: for every n >= 1 and every k, k is the n-th term
--     of A318712 if and only if k = p + 1 where p is the (n+1)-th term of A225184. The n-th term
--     (n >= 1) of a set is an element of it with exactly n - 1 smaller elements (`Nat.count`).
-- source:
--   https://oeis.org/A318712

import Mathlib
import Definitions.hex_76.hex_f1.Def_Sublemma_Rem_oeis_a318712

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a318712 : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    (isTerm k ∧ Nat.count isTerm k = n - 1) ↔
      ∃ p, k = p + 1 ∧ isA225184 p ∧ Nat.count isA225184 p = n := by sorry
end Sublemma.OEIS
