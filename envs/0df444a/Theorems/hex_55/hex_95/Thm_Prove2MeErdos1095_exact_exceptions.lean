-- Prove2me | Theorems.hex_55.hex_95.Thm_Prove2MeErdos1095_exact_exceptions
-- name    : Prove2MeErdos1095.exact_exceptions
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:36.895111+00:00
-- url     : https://prove2.me/theorems/55957794-a4f4-5bc9-b240-36dce0956110
-- title:
--   The binomial bound holds exactly outside three indices
-- statement:
--   At each index k of at least two, there is an integer strictly between k+1 and the least common multiple of 1 through k whose binomial coefficient with lower index k has every prime factor greater than k, exactly when k is outside the set {2, 3, 6}. [Original question](https://users.renyi.hu/~p_erdos/1974-01.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/erdos-1095-uniform-lcm/PROOF.md) · [Verification](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/erdos-1095-uniform-lcm/REVIEW.md)
-- source:
--   Ecklund, Erdős and Selfridge, A new function associated with the prime factors of binomial coefficients (1974), pp. 647, 649, https://users.renyi.hu/~p_erdos/1974-01.pdf

import Mathlib

theorem Prove2MeErdos1095.exact_exceptions (k : ℕ) (hk : 2 ≤ k) :
    (∃ n : ℕ, k + 1 < n ∧ n < (Finset.Icc 1 k).lcm id ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by sorry
