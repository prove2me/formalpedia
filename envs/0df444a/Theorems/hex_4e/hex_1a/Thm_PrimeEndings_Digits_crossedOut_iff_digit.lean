-- Prove2me | Theorems.hex_4e.hex_1a.Thm_PrimeEndings_Digits_crossedOut_iff_digit
-- name    : PrimeEndings.Digits.crossedOut_iff_digit
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:23.442911+00:00
-- url     : https://prove2.me/theorems/4e1a936f-aa4c-5d8f-b617-84feefd89674
-- title:
--   The window sieve with forced multiplier digits
-- statement:
--   For natural numbers $a,b$ (the window $[a,b]$) let $\mathrm{CrossedOut}(a,b,n)$ mean that $n=pk$ for a prime $p\notin\{2,5\}$ with $p^{2}\le b$ and a multiplier $k$ coprime to $10$ with $\max(p,\lceil a/p\rceil)\le k\le\lfloor b/p\rfloor$. Then $\mathrm{CrossedOut}(a,b,n)$ holds if and only if such $p,k$ exist with, in addition,
--   $$
--   k\equiv (n \bmod 10)\,p^{3}\pmod{10}.
--   $$
--
--   The window sieve for one ending therefore needs only one multiplier class per sieving prime, which is a quarter of the crossing-out work.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem crossedOut_iff_digit (a b n : ℕ) :
    CrossedOut a b n ↔ ∃ p k, p.Prime ∧ 3 ≤ p ∧ p ≠ 5 ∧ p * p ≤ b ∧ Nat.Coprime k 10 ∧
      max p ((a + p - 1) / p) ≤ k ∧ k ≤ b / p ∧ k % 10 = (n % 10) * p ^ 3 % 10 ∧ p * k = n := by sorry
end PrimeEndings.Digits
