-- Prove2me | Theorems.hex_9b.hex_76.Thm_PrimeEndings_Digits_cofactor_ending
-- name    : PrimeEndings.Digits.cofactor_ending
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:34.634484+00:00
-- url     : https://prove2.me/theorems/9b7617f6-be20-562d-84db-1eca72cf96a5
-- title:
--   The last digit of the cofactor is forced (multiply by p cubed)
-- statement:
--   Here $n \bmod 10$ is the last decimal digit of $n$, and $\gcd(p,10)=1$ means $p$ ends in $1,3,7$ or $9$.
--
--   If $\gcd(p,10)=1$, then for every $k$
--   $$
--   k \bmod 10=\big((pk \bmod 10)\cdot p^{3}\big)\bmod 10 .
--   $$
--
--   So if a prime $p\notin\{2,5\}$ divides $n$, the other factor $n/p$ must end in the single digit $(n \bmod 10)\,p^{3} \bmod 10$. For example $1287=3\cdot 429$ and $7\cdot 3^{3}=189$ ends in $9$, as does $429$.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem cofactor_ending {p : ℕ} (hp : Nat.Coprime p 10) (k : ℕ) :
    k % 10 = (p * k % 10) * p ^ 3 % 10 := by sorry
end PrimeEndings.Digits
