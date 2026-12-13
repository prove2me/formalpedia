-- Prove2me | Theorems.hex_53.hex_9b.Thm_ThreePrimes_sum_min_block_le
-- name    : ThreePrimes.sum_min_block_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:36.195306+00:00
-- url     : https://prove2.me/theorems/539b36af-5d8f-5d63-a445-9a7934a5e958
-- title:
--   The min(Y, 1/‖αh‖) sum over a block of length q/2
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. Let $Y \ge 0$ and $g : \mathbb Z \to \mathbb R$ with $g(h) \le Y$ and $g(h)\|\alpha h\| \le 1$ for all $h$. For every $B$ and every $t \subseteq (B, B + \lfloor q/2 \rfloor]$,
--   $$\sum_{h \in t} g(h) \le 2Y + 4q(1 + \log 2q).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Spacing.lean#L196-L225

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_min_block_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1) (B : ℤ) (t : Finset ℤ)
    (ht : t ⊆ Ioc B (B + (q / 2 : ℕ))) :
    ∑ h ∈ t, g h ≤ 2 * Y + 4 * q * (1 + Real.log (2 * q)) := by sorry
