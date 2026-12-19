-- Prove2me | Theorems.hex_49.hex_46.Thm_LiPrimeGaps168_two_hits
-- name    : LiPrimeGaps168.two_hits
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:02:38.043105+00:00
-- url     : https://prove2.me/theorems/4946c98d-f513-5833-b293-5e99dea024eb
-- title:
--   Two primes in arbitrarily large translates of Li's tuple
-- statement:
--   Let $H=\{0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168\}$. For every natural threshold $B$, there is an integer $n\ge B$ and two shifts $a<b$ in $H$ such that $n+a$ and $n+b$ are prime.
-- source:
--   Xinrui Li, Prime gaps of at most 168 from a 37-dimensional sieve, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/paper/main.pdf, Equation (1) on p. 3 and the first paragraph on p. 4

import Mathlib
open Filter

namespace LiPrimeGaps168
theorem two_hits :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      ∃ a ∈ ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ),
      ∃ b ∈ ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ),
      a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b) := by sorry
end LiPrimeGaps168
