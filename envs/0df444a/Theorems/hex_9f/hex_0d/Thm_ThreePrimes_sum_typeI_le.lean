-- Prove2me | Theorems.hex_9f.hex_0d.Thm_ThreePrimes_sum_typeI_le
-- name    : ThreePrimes.sum_typeI_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:48.223304+00:00
-- url     : https://prove2.me/theorems/9f0d61c5-8f89-5d98-8e9a-22302e70bd23
-- title:
--   The type I sum bound
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. Let $N, U \in \mathbb N$, $K > 0$ and $G$ with $G(m) \le KN/m$ and $G(m)\|\alpha m\| \le K$ for $1 \le m \le U$. Then
--   $$\sum_{1 \le m \le U} G(m) \le K\Big(\big(\tfrac{4U}{q} + 1\big)4q(1 + \log 2q) + 4q + \tfrac{8N}{q}(1 + \log U)\Big).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ExpSums.lean#L149-L298

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_typeI_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} {K : ℝ} (hK : 0 < K) (G : ℕ → ℝ)
    (hGN : ∀ m ∈ Ioc 0 U, G m ≤ K * (N / m)) (hGd : ∀ m ∈ Ioc 0 U, G m * distInt (α * m) ≤ K) :
    ∑ m ∈ Ioc 0 U, G m ≤
      K * ((4 * U / q + 1) * (4 * q * (1 + Real.log (2 * q))) + 4 * q +
        8 * N / q * (1 + Real.log U)) := by sorry
