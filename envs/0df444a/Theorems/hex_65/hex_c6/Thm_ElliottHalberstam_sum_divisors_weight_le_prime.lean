-- Prove2me | Theorems.hex_65.hex_c6.Thm_ElliottHalberstam_sum_divisors_weight_le_prime
-- name    : ElliottHalberstam.sum_divisors_weight_le_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:52:56.409312+00:00
-- url     : https://prove2.me/theorems/65c63160-7ac6-59dd-bcdb-7573060a78a8
-- title:
--   Swapping the order in a divisor-weighted sum
-- statement:
--   For $Q \in \mathbb N$ and $P : \mathbb N \to \mathbb R_{\ge 0}$,
--   $$\sum_{q \le Q} \frac{1}{\varphi(q)} \sum_{d \mid q,\ d \ge 2} P(d) \le \sum_{k \le Q} \frac{1}{\varphi(k)} \sum_{2 \le d \le Q/k} \frac{P(d)}{\varphi(d)}.$$
--
--   _Role:_ uses $\varphi(dk) \ge \varphi(d)\varphi(k)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L175-L218

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_divisors_weight_le_prime (Q : ℕ) (P : ℕ → ℝ) (hP : ∀ d, 0 ≤ P d) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d ≤
      ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
        ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * P d := by sorry
