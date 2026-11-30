-- Prove2me | Theorems.hex_90.hex_0c.Thm_GM_supersingular_prime_divisibility
-- name    : GM.supersingular_prime_divisibility
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T21:28:28.888272+00:00
-- url     : https://prove2.me/theorems/900c17ec-cf1c-4b17-9760-77a91572b873
-- title:
--   Ogg's observation: the prime divisors of the monster's order are exactly the supersingular primes
-- statement:
--   Ogg's observation as a divisibility statement: a prime number p divides the order of the monster group if and only if p is one of the fifteen supersingular primes 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71 - the primes for which 'the Riemann surface resulting from taking the quotient of the hyperbolic plane by Gamma0(p)+ has genus zero'.  Ogg 'noticed that these were precisely the prime factors of the group's size'.  The statement is restricted to prime p: the if and only if is false for composites (e.g. 4 divides the order but is not on the list).
-- source:
--   Wikipedia, Monstrous moonshine (section Generalized moonshine) and List of unsolved problems in mathematics, https://en.wikipedia.org/wiki/Monstrous_moonshine , https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics (source of the quoted statements, reproduced verbatim in the definition file) ('the Riemann surface resulting from taking the quotient of the hyperbolic plane by Γ0(p)+ has genus zero exactly for p = 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59 or 71', 'he noticed that these were precisely the prime factors of the group’s size')

import Mathlib
import Definitions.hex_ec.hex_a5.Def_GM

/-!
Ogg's observation: "he noticed that these were precisely the prime factors of the
group's size" — a prime divides the order of the monster group if and only if it is one
of the fifteen supersingular primes "p = 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47,
59 or 71" for which "the Riemann surface resulting from taking the quotient of the
hyperbolic plane by Γ0(p)+ has genus zero".
-/

namespace GM

theorem supersingular_prime_divisibility (p : ℕ) (hp : Nat.Prime p) :
    p ∣ GM.monsterOrder ↔ p ∈ GM.supersingularPrimes := by sorry

end GM
