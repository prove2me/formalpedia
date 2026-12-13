-- Prove2me | Theorems.hex_b7.hex_21.Thm_ThreePrimes_norm_major_le
-- name    : ThreePrimes.norm_major_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:03.949054+00:00
-- url     : https://prove2.me/theorems/b7217edd-c5da-5819-a293-433ca58b8b9e
-- title:
--   The major-arc approximation on each arc
-- statement:
--   Let $\mathcal I_P = \{(q, a) : 1 \le q \le P,\ 0 \le a < q,\ (a, q) = 1\}$ (`arcIdx`). For $M, N, L$, the major arc around $a/q$ is $\mathfrak M(q, a) = \{0 \le j < M : \|j/M - a/q\| \le L/N\}$ (`arc`), and the minor arcs $\mathfrak m$ are the $j < M$ in no major arc (`minor`). Let $N \ge 1$, $C \ge 0$, and assume $|S(N, a/q + \beta) - \frac{\mu(q)}{\varphi(q)}T(N, \beta)| \le \varphi(q)\frac{CN}{(\log N)^A}(1 + 2\pi|\beta|N) + q\log N$ for all $q \ge 1$, $(a, q) = 1$, $\beta$. Then for $(q, a) \in \mathcal I_P$ and $j \in \mathfrak M(q, a)$, with $c(q) = \mu(q)/\varphi(q)$,
--   $$|S(N, j/M) - c(q)T(N, j/M - a/q)| \le P\frac{CN}{(\log N)^A}(1 + 2\pi L) + P\log N.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Conditional.lean#L247-L288

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.norm_major_le {C A : ℝ} {N M L P : ℕ} (hN : 1 ≤ N)
    (hmaj : ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a q → ∀ β : ℝ,
      ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
        q.totient * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) + q * Real.log N)
    (hC : 0 ≤ C) {x : Σ _ : ℕ, ℕ} (hx : x ∈ arcIdx P) {j : ℕ} (hj : j ∈ arc M N L x) :
    ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤
      P * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * L)) + P * Real.log N := by sorry
