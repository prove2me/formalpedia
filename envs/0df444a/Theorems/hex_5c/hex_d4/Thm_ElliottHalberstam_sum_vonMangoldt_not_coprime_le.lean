-- Prove2me | Theorems.hex_5c.hex_d4.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le
-- name    : ElliottHalberstam.sum_vonMangoldt_not_coprime_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:47:24.844878+00:00
-- url     : https://prove2.me/theorems/5cd4efaa-1761-5071-a583-f423ad2aa887
-- title:
--   Σ_{n ≤ N, (n, q) > 1} Λ(n) ≤ q log N
-- statement:
--   For $q \ne 0$ and $N \in \mathbb{N}$,
--   $$\sum_{\substack{n \le N\\ (n,q) > 1}}\Lambda(n) \le q\log N .$$
--
--   _Role:_ bounds the error from passing to primitive characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PrimePowers.lean#L43-L70

import Mathlib

open Finset ArithmeticFunction

theorem ElliottHalberstam.sum_vonMangoldt_not_coprime_le {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n ≤ q * Real.log N := by sorry
