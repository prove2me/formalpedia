-- Prove2me | Theorems.hex_bf.hex_be.Thm_LefebvreVariations_wieferich_primes_le_twenty_thousand
-- name    : LefebvreVariations.wieferich_primes_le_twenty_thousand
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:17:50.451219+00:00
-- url     : https://prove2.me/theorems/bfbe5766-cb5d-449f-8e9b-ca93013c68f6
-- title:
--   Lefebvre's variations, No. 290 — on a theme by Wieferich: the only Wieferich primes up to 20000 are 1093 and 3511
-- statement:
--   The primes $p\le 20000$ with $p^2\mid 2^{p-1}-1$ are exactly $1093$ and $3511$:
--   $$\{\,p \text{ prime} : p\le 20000,\ p^2 \mid 2^{p-1}-1\,\}=\{1093,\,3511\}.$$
--
--   The non-Wieferich prime conjecture asks for infinitely many primes with $p^2\nmid 2^{p-1}-1$ (a statement widely expected, and in fact implied by the $abc$ conjecture). Here the complementary Wieferich primes are listed exactly in the first range of size $2\cdot 10^4$.
--
--   **Formalization Note** The divisibility is the parent's `((p : ℤ)^2 ∣ 2^(p - 1) - 1)` with `p - 1` natural subtraction, harmless since $p\ge 2$ for a prime. The set is $\{p : \mathrm{Prime}\ p \wedge p\le 20000\wedge\dots\}$ and is claimed equal to the two-element set.
--
--   **Why this is a variation.** Variation of the open platform problem non_wieferich_prime_conjecture. It is the complementary finite statement in the parent's own divisibility condition: the exact list of primes up to 20000 for which the parent's non-Wieferich predicate fails. It is a first finite range of the problem, a partial result a prover can check by computation; no formal link to infinitude is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   A. Wieferich (1909), Beeger (1922) found 3511; later searches (Crandall-Dilcher-Pomerance 1997, Dorais-Klyve 2011) found no others in very large ranges (names and dates cited from memory). The range below 20000 was recomputed independently in python. The statement follows the platform theorem non_wieferich_prime_conjecture.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem wieferich_primes_le_twenty_thousand :
    {p : ℕ | Nat.Prime p ∧ p ≤ 20000 ∧ ((p : ℤ)^2 ∣ 2^(p - 1) - 1)} = {1093, 3511} := by sorry
end LefebvreVariations
