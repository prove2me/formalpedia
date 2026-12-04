-- Prove2me | Theorems.hex_56.hex_53.Thm_PrimeEndings_Digits_prime_iff_ending_sieve
-- name    : PrimeEndings.Digits.prime_iff_ending_sieve
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:22.34188+00:00
-- url     : https://prove2.me/theorems/56538033-5b64-513b-babf-fb7c5870cca2
-- title:
--   Primes above 5 are exactly the survivors of the sieve for their ending
-- statement:
--   For every natural number $n$,
--   $$
--   \big(n \text{ prime and } n>5\big)\iff n>5,\ \gcd(n,10)=1,\ \text{and no prime } p \text{ with } p^{2}\le n \text{ gives } n=pk \text{ with } k\equiv (n \bmod 10)\,p^{3}\!\!\pmod{10}.
--   $$
--
--   This combines the correctness of the last-digit sieve ($\mathrm{Survives}(n)\iff n$ prime and $n>5$) with the forced multiplier digit: sieving the numbers ending in a single digit $d$, with each prime using only the multipliers ending in $d\,p^{3}\bmod 10$, keeps exactly the primes ending in $d$.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem prime_iff_ending_sieve (n : ℕ) :
    (n.Prime ∧ 5 < n) ↔ 5 < n ∧ Nat.Coprime n 10 ∧
      ∀ p k, p.Prime → p * p ≤ n → k % 10 = (n % 10) * p ^ 3 % 10 → p * k ≠ n := by sorry
end PrimeEndings.Digits
