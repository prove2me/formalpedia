-- Prove2me | Theorems.hex_b3.hex_ed.Thm_BoundedPrimeGap_bounded_prime_gap_158
-- name    : BoundedPrimeGap.bounded_prime_gap_158
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-19T09:55:36.030487+00:00
-- url     : https://prove2.me/theorems/b3ed8531-1099-5eb1-9a94-e231f516289d
-- title:
--   Bounded prime gaps: $H_1 \le 158$
-- statement:
--   There are infinitely many primes $p$ for which some prime $q$ satisfies $p<q\le p+158$. Equivalently, infinitely many consecutive-prime gaps $p_{n+1}-p_n$ are at most $158$, that is, $H_1=\liminf_{n\to\infty}(p_{n+1}-p_n)\le 158$. The statement only asks for some prime $q$ in the interval, not that $q$ be the next prime after $p$.
-- source:
--   Song and Yue, *Bounded Gaps Between Primes: An Upper Bound of 158*, Hexagon preprint 2612.02650v1, 2026, https://hexagonmath.org/2612.02650v1 — Theorem 5.89 (`thm:joint_gaps`) and Theorem 5.97 (`thm:paired_admissible_translates`); campaign template `BoundedPrimeGap.bounded_prime_gap_{{value}}` with value 158.

import Mathlib

namespace BoundedPrimeGap

theorem bounded_prime_gap_158 :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 158}.Infinite := by
  sorry

end BoundedPrimeGap
