-- Prove2me | Theorems.hex_b9.hex_c1.Thm_PrimeEndings_Digits_not_square_of_ending
-- name    : PrimeEndings.Digits.not_square_of_ending
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:34.393259+00:00
-- url     : https://prove2.me/theorems/b9c1da65-ccd0-5588-a972-d540f694612a
-- title:
--   A number ending in 3 or 7 is never a perfect square
-- statement:
--   Let $n$ be a natural number with $n \bmod 10\in\{3,7\}$. Then there is no natural number $m$ with
--   $$
--   m^{2}=n .
--   $$
--
--   Squares end only in $0,1,4,5,6,9$. In particular a candidate ending in $3$ or $7$ can never be the square $p^{2}$ of a sieving prime.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem not_square_of_ending (n : ℕ) (h : n % 10 = 3 ∨ n % 10 = 7) : ∀ m, m * m ≠ n := by sorry
end PrimeEndings.Digits
