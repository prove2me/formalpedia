-- Prove2me | Theorems.hex_d9.hex_1a.Thm_ThreePrimes_sum_min_Ioc_le
-- name    : ThreePrimes.sum_min_Ioc_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:35.855508+00:00
-- url     : https://prove2.me/theorems/d91a3baf-4788-5ece-b8d7-7d2659300633
-- title:
--   The min(Y, 1/‖αh‖) sum over an interval
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. Let $Y \ge 0$ and $g : \mathbb Z \to \mathbb R$ with $0 \le g(h) \le Y$ and $g(h)\|\alpha h\| \le 1$. For all $A \in \mathbb Z$, $K \in \mathbb N$,
--   $$\sum_{A < h \le A + K} g(h) \le \Big(\frac{4K}{q} + 1\Big)\big(2Y + 4q(1 + \log 2q)\big).$$
--
--   _Role:_ the standard lemma behind Vinogradov's type I and type II estimates.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Spacing.lean#L258-L301

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_min_Ioc_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hg0 : ∀ h, 0 ≤ g h) (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1)
    (A : ℤ) (K : ℕ) :
    ∑ h ∈ Ioc A (A + K), g h ≤
      (4 * K / q + 1) * (2 * Y + 4 * q * (1 + Real.log (2 * q))) := by sorry
