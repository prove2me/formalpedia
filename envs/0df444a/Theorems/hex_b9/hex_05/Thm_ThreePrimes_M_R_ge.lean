-- Prove2me | Theorems.hex_b9.hex_05.Thm_ThreePrimes_M_R_ge
-- name    : ThreePrimes.M_R_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:27.578376+00:00
-- url     : https://prove2.me/theorems/b905cfce-c22c-509b-984b-47f4582af3de
-- title:
--   The lower bound for R(N) from major and minor arcs
-- statement:
--   Let $\mathcal I_P = \{(q, a) : 1 \le q \le P,\ 0 \le a < q,\ (a, q) = 1\}$ (`arcIdx`). For $M, N, L$, the major arc around $a/q$ is $\mathfrak M(q, a) = \{0 \le j < M : \|j/M - a/q\| \le L/N\}$ (`arc`), and the minor arcs $\mathfrak m$ are the $j < M$ in no major arc (`minor`). Let $M > 2N$, $P, L \ge 1$, $2LP^2 < N$, and $S_{\max}, \delta \ge 0$ with $|S(N, j/M)| \le S_{\max}$ on $\mathfrak m$ and $|S(N, j/M) - c(q)T(N, j/M - a/q)| \le \delta$ on each $\mathfrak M(q, a)$, where $c(q) = \mu(q)/\varphi(q)$. With $\Lambda_2 = \sum_{n \le N}\Lambda(n)^2$,
--   $$M K_3(N)\operatorname{Re}\sum_{q \le P} c(q)^3c_q(-N) - \Big(S_{\max}M\Lambda_2 + \tfrac32P^2\delta(M\Lambda_2 + MN) + P^2\tfrac{N}{2L}MN\Big) \le M R(N).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Assembly.lean#L64-L211

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.M_R_ge {N M L P : ℕ} (hM : 2 * N < M) (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N)
    (hL : 1 ≤ L) {Smax δ : ℝ} (hS0 : 0 ≤ Smax) (hδ0 : 0 ≤ δ)
    (hmin : ∀ j ∈ minor M N L P, ‖S N (j / M)‖ ≤ Smax)
    (hmaj : ∀ x ∈ arcIdx P, ∀ j ∈ arc M N L x,
      ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤ δ) :
    M * K3 N * (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re -
        (Smax * (M * Lambda2 N) + P ^ 2 * (3 / 2 * δ * (M * Lambda2 N + M * N)) +
          P ^ 2 * (N / (2 * L) * (M * N))) ≤ M * R N := by sorry
