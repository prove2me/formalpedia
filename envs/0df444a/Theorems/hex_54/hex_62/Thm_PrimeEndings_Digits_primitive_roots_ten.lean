-- Prove2me | Theorems.hex_54.hex_62.Thm_PrimeEndings_Digits_primitive_roots_ten
-- name    : PrimeEndings.Digits.primitive_roots_ten
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:22.739951+00:00
-- url     : https://prove2.me/theorems/5462ddf7-b833-5a61-84e3-2f6c1201552c
-- title:
--   3 and 7 are primitive roots modulo 10
-- statement:
--   Here $n \bmod 10$ is the last decimal digit of $n$, and $\gcd(p,10)=1$ means $p$ ends in $1,3,7$ or $9$.
--
--   For every $u$ with $\gcd(u,10)=1$ there are exponents $k,k'<4$ with
--   $$
--   3^{k}\equiv u \pmod{10}\qquad\text{and}\qquad 7^{k'}\equiv u \pmod{10}.
--   $$
--
--   So the powers of $3$, and also the powers of $7$, run through all four endings $1,3,7,9$; the group of last digits coprime to $10$ is cyclic of order $4$.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem primitive_roots_ten (u : ℕ) (hu : Nat.Coprime u 10) :
    (∃ k < 4, 3 ^ k % 10 = u % 10) ∧ (∃ k < 4, 7 ^ k % 10 = u % 10) := by sorry
end PrimeEndings.Digits
