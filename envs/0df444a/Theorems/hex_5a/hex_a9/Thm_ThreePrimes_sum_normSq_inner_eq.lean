-- Prove2me | Theorems.hex_5a.hex_a9.Thm_ThreePrimes_sum_normSq_inner_eq
-- name    : ThreePrimes.sum_normSq_inner_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:07.633479+00:00
-- url     : https://prove2.me/theorems/5aa9741c-fb2a-52c7-b168-f1ce5c2d6110
-- title:
--   Expanding the square in the type II sum
-- statement:
--   For $\alpha \in \mathbb R$, $N, M_1, M_2$ with $M_1 \ge 1$ and $b : \mathbb N \to \mathbb C$,
--   $$\sum_{M_1 < m \le M_2} \Big|\sum_{1 \le k \le N/m} b_k\, e(mk\alpha)\Big|^2 = \sum_{k, k' \le N/M_1} b_k \overline{b_{k'}}\, I(k, k'),$$
--   where $I(k, k') = \sum_{M_1 < m \le M_2,\ mk, mk' \le N} e\big(m(k - k')\alpha\big)$ (`innerII`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/TypeII.lean#L45-L93

import Mathlib
import Definitions.hex_51.hex_c1.Def_TP_ThreePrimes_TypeII

open Finset Complex ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_normSq_inner_eq (α : ℝ) (N M₁ M₂ : ℕ) (hM1 : 1 ≤ M₁) (b : ℕ → ℂ) :
    ((∑ m ∈ Ioc M₁ M₂, ‖∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Ioc 0 (N / M₁), ∑ k' ∈ Ioc 0 (N / M₁),
        b k * (starRingEnd ℂ) (b k') * innerII α N M₁ M₂ k k' := by sorry
