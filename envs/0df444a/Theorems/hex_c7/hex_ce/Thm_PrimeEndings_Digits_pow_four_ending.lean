-- Prove2me | Theorems.hex_c7.hex_ce.Thm_PrimeEndings_Digits_pow_four_ending
-- name    : PrimeEndings.Digits.pow_four_ending
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:21.238525+00:00
-- url     : https://prove2.me/theorems/c7ce9f3d-ef6e-581a-8286-34f2ebef64e3
-- title:
--   The fourth power of a number ending in 1, 3, 7 or 9 ends in 1
-- statement:
--   Here $n \bmod 10$ is the last decimal digit of $n$, and $\gcd(p,10)=1$ means $p$ ends in $1,3,7$ or $9$.
--
--   If $\gcd(p,10)=1$, then
--   $$
--   p^{4}\equiv 1 \pmod{10}.
--   $$
--
--   This is Euler's theorem for the modulus $10$, where $\varphi(10)=4$. It says that multiplying by $p^{3}$ undoes multiplying by $p$ as far as the last digit is concerned.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem pow_four_ending {p : ℕ} (hp : Nat.Coprime p 10) : p ^ 4 % 10 = 1 := by sorry
end PrimeEndings.Digits
