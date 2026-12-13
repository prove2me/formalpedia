-- Prove2me | Theorems.hex_99.hex_4c.Thm_ThreePrimes_exists_norm_LSeries_vmSub_le_of_im_le
-- name    : ThreePrimes.exists_norm_LSeries_vmSub_le_of_im_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:22.575466+00:00
-- url     : https://prove2.me/theorems/994c638b-4aa6-513d-b411-88961fbda814
-- title:
--   Σ (Λ(n) − 1)(log n)^k n^(−s) is bounded near s = 1
-- statement:
--   For $k \in \mathbb N$ and $T \ge 0$ there is $C$ with
--   $$\Big|\sum_n \frac{(\Lambda(n) - 1)(\log n)^k}{n^s}\Big| \le C$$
--   for all $1 < \operatorname{Re} s \le 2$, $|\operatorname{Im} s| \le T$.
--
--   _Role:_ the pole of $-\zeta'/\zeta$ at $s = 1$ cancels against that of $\zeta$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaPole.lean#L132-L152

import Mathlib
import Definitions.hex_5c.hex_46.Def_TP_ThreePrimes_ZetaPole

open Complex Filter Topology LSeries
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes

theorem ThreePrimes.exists_norm_LSeries_vmSub_le_of_im_le (k : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ T →
      ‖LSeries (fun n ↦ ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k) s‖ ≤ C := by sorry
