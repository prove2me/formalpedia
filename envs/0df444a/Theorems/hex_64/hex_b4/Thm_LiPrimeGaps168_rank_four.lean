-- Prove2me | Theorems.hex_64.hex_b4.Thm_LiPrimeGaps168_rank_four
-- name    : LiPrimeGaps168.rank_four
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:02:05.20807+00:00
-- url     : https://prove2.me/theorems/64b4eb25-0237-51f8-ac0a-eb3180cd5456
-- title:
--   The normalized rank-four hyper-Kloosterman bound for primes $p\ge 19$
-- statement:
--   Let $p\ge19$ be prime, $\psi$ a nontrivial complex additive character of $\mathbb F_p$, and $c\in\mathbb F_p^\times$. Prove the estimate
--   $$\left|\frac{1}{p\sqrt p}\sum_{uvwt=c}\psi(u+v+w+t)\right|\le4,$$
--   where the sum runs over ordered quadruples in $\mathbb F_p^4$.
-- source:
--   Xinrui Li, Prime gaps of at most 168 from a 37-dimensional sieve, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/paper/main.pdf, Appendix A, Input A.1, p. 46

import Mathlib
open Filter

namespace LiPrimeGaps168
theorem rank_four (p : ℕ) [Fact p.Prime] (hp : 19 ≤ p)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) (c : ZMod p) (hc : c ≠ 0) :
    ‖(∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p, ∑ t : ZMod p,
      if u * v * w * t = c then ψ (u + v + w + t) else 0) /
        ((p : ℂ) * (Real.sqrt p : ℂ))‖ ≤ 4 := by sorry
end LiPrimeGaps168
