-- Prove2me | Theorems.hex_8c.hex_82.Thm_LiPrimeGaps168_gap_bound
-- name    : LiPrimeGaps168.gap_bound
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:02:48.28357+00:00
-- url     : https://prove2.me/theorems/8c82f1da-f8b1-5f7a-81d9-8b214d73b2af
-- title:
--   Consecutive prime gaps of at most $168$ infinitely often
-- statement:
--   Write $p_n$ for the primes in increasing order, starting at $p_0=2$. Prove unconditionally that $\liminf_{n\to\infty}(p_{n+1}-p_n)\le 168$. Equivalently, infinitely many consecutive prime pairs have gap at most $168$.
-- source:
--   Xinrui Li, Prime gaps of at most 168 from a 37-dimensional sieve, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/paper/main.pdf, Theorem 1.1, p. 3

import Mathlib
open Filter

namespace LiPrimeGaps168
theorem gap_bound :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) -
      (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 := by sorry
end LiPrimeGaps168
