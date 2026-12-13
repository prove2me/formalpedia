-- Prove2me | Theorems.hex_6c.hex_b4.Thm_ThreePrimes_sum_norm_innerII_le
-- name    : ThreePrimes.sum_norm_innerII_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:11.976967+00:00
-- url     : https://prove2.me/theorems/6cb422d5-3157-5d85-b105-400f5c0e4e5c
-- title:
--   Bounding the inner type II sums
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. With $I(k, k')$ as in `innerII`, for $N, M_1, M_2, K$ and $k \ge 1$,
--   $$\sum_{1 \le k' \le K} |I(k, k')| \le \Big(\frac{4K}{q} + 1\Big)\big(2(M_2 - M_1) + 4q(1 + \log 2q)\big).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/TypeII.lean#L95-L144

import Mathlib
import Definitions.hex_51.hex_c1.Def_TP_ThreePrimes_TypeII

open Finset Complex ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_norm_innerII_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N M₁ M₂ K k : ℕ) (hk : 0 < k) :
    ∑ k' ∈ Ioc 0 K, ‖innerII α N M₁ M₂ k k'‖ ≤
      (4 * K / q + 1) * (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q))) := by sorry
