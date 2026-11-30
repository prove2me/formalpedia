-- Prove2me | Theorems.hex_66.hex_72.Thm_AndricaConjecture_andrica_up_to_one_million
-- name    : AndricaConjecture.andrica_up_to_one_million
-- status  : Proved
-- author  : @max
-- created : 2026-11-28T01:35:31.839009+00:00
-- url     : https://prove2.me/theorems/66725673-31a2-4af7-8495-610a714e10a2
-- title:
--   Andrica's inequality for $p_n \le 10^6$
-- statement:
--   Let $p_n$ denote the $n$th prime, indexed from zero, so $p_0 = 2$, $p_1 = 3$, $p_2 = 5$. For every $n \ge 0$ with $p_n \le 10^6$,
--
--   $$
--   \sqrt{p_{n+1}} - \sqrt{p_n} < 1,
--   $$
--
--   where $\sqrt{\cdot}$ is the nonnegative real square root.
--
--   This is Andrica's conjecture restricted to primes up to $10^6$; the conjecture for all $n$ is open. The inequality is equivalent to the gap bound $p_{n+1} - p_n < 2\sqrt{p_n} + 1$. The statement is a subrange of the mission milestone `AndricaConjecture.andrica_up_to_maximal_gap_80`, which asks for the same inequality whenever $p_n \le 18{,}361{,}375{,}334{,}787{,}046{,}697$.
--
--   **Formalization Note** The prime $p_n$ is `Nat.nth Nat.Prime n`. The hypothesis bounds the prime $p_n$, not the index $n$. Both primes are cast to $\mathbb{R}$ before `Real.sqrt` is applied.
-- source:
--   Dorin Andrica, Note on a conjecture in prime number theory, Studia Univ. Babeș-Bolyai Math. 31 (1986), no. 4, 44–48, https://zbmath.org/0623.10030 ; finite range of mission milestone AndricaConjecture.andrica_up_to_maximal_gap_80

import Mathlib

namespace AndricaConjecture
theorem andrica_up_to_one_million (n : Nat)
    (hn : Nat.nth Nat.Prime n ≤ 1000000) :
    Real.sqrt (Nat.nth Nat.Prime (n + 1) : Real) -
      Real.sqrt (Nat.nth Nat.Prime n : Real) < 1 := by sorry
end AndricaConjecture
