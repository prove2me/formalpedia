-- Prove2me | Theorems.hex_5d.hex_22.Thm_ThreePrimes_typeII_sq_le
-- name    : ThreePrimes.typeII_sq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:10.236818+00:00
-- url     : https://prove2.me/theorems/5d22bb11-68b9-5447-9ce1-bfb7e62db2fe
-- title:
--   The type II bilinear estimate
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. Let $M_1 \ge 1$, $|a_m| \le A$ and $|b_k| \le B$. With $K = \lfloor N/M_1 \rfloor$ and $H = M_2 - M_1$,
--   $$\Big|\sum_{M_1 < m \le M_2} a_m \sum_{1 \le k \le N/m} b_k e(mk\alpha)\Big|^2 \le HA^2 \cdot B^2 K\Big(\frac{4K}{q} + 1\Big)\big(2H + 4q(1 + \log 2q)\big).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/TypeII.lean#L146-L197

import Mathlib
import Definitions.hex_51.hex_c1.Def_TP_ThreePrimes_TypeII

open Finset Complex ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.typeII_sq_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N M₁ M₂ : ℕ) (hM1 : 1 ≤ M₁) {A B : ℝ}
    (am b : ℕ → ℂ) (ha : ∀ m, ‖am m‖ ≤ A) (hb : ∀ k, ‖b k‖ ≤ B) :
    ‖∑ m ∈ Ioc M₁ M₂, am m * ∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
      ((M₂ - M₁ : ℕ) * A ^ 2) * (B ^ 2 * (N / M₁ : ℕ) * ((4 * (N / M₁ : ℕ) / q + 1) *
        (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q))))) := by sorry
