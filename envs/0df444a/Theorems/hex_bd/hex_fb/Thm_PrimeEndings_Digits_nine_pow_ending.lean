-- Prove2me | Theorems.hex_bd.hex_fb.Thm_PrimeEndings_Digits_nine_pow_ending
-- name    : PrimeEndings.Digits.nine_pow_ending
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:22.126481+00:00
-- url     : https://prove2.me/theorems/bdfbe9ba-9bec-5aa2-80f1-d42aa9d22019
-- title:
--   Powers of 9 end only in 1 or 9
-- statement:
--   For every $k\ge 0$,
--   $$
--   9^{k}\bmod 10\in\{1,9\}.
--   $$
--
--   Together with the fact that powers of $1$ end in $1$, this shows that $3$ and $7$ are the only primitive roots modulo $10$.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem nine_pow_ending (k : ℕ) : 9 ^ k % 10 = 1 ∨ 9 ^ k % 10 = 9 := by sorry
end PrimeEndings.Digits
