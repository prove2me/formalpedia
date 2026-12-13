-- Prove2me | Theorems.hex_c5.hex_ac.Thm_ThreePrimes_norm_S_sub_major_le
-- name    : ThreePrimes.norm_S_sub_major_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:03.223171+00:00
-- url     : https://prove2.me/theorems/c5ac9ebe-4a81-52d4-b242-787bed847501
-- title:
--   S(N, a/q + β) on a major arc
-- statement:
--   Let $q \ge 1$, $(a, q) = 1$, $N \in \mathbb N$, $\beta \in \mathbb R$, and suppose $|\psi(m; q, b) - m/\varphi(q)| \le E$ for every $b$ coprime to $q$ and every $m \le N$. With $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$ and $T(N, \beta) = \sum_{1 \le n \le N} e(n\beta)$,
--   $$\Big|S(N, a/q + \beta) - \frac{\mu(q)}{\varphi(q)}T(N, \beta)\Big| \le \varphi(q)\,E\,(1 + 2\pi|\beta|N) + q\log N.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/MajorArcs.lean#L159-L262

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.norm_S_sub_major_le {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : IsCoprime a q) (N : ℕ) (β : ℝ)
    {E : ℝ} (hE : ∀ b ∈ (range q).filter (fun b ↦ Nat.Coprime b q), ∀ m ≤ N,
      |psiMod m q b - m / q.totient| ≤ E) :
    ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
      q.totient * (E * (1 + 2 * Real.pi * |β| * N)) + q * Real.log N := by sorry
