-- Prove2me | Theorems.hex_80.hex_a0.Thm_ElliottHalberstam_norm_sum_le_of_smooth
-- name    : ElliottHalberstam.norm_sum_le_of_smooth
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:05:45.453976+00:00
-- url     : https://prove2.me/theorems/80a0ab6f-8f03-5150-8c8c-80983e54d29c
-- title:
--   Removing the smoothing weight
-- statement:
--   Let $b : \mathbb{N} \to \mathbb{C}$, $y, h > 0$, $\beta \ge 0$, and suppose $|b(n)| \le \beta$ for $y < n \le y + h$. Then
--   $$\Big|\sum_{1 \le n \le y} b(n)\Big| \le \frac{(y+h)\,|S_b(y+h)| + y\,|S_b(y)|}{h} + (h+1)\beta,$$
--   where $S_b(t) = \sum_{1 \le n \le t} b(n)(1 - n/t)$ (`smoothSum`).
--
--   _Role:_ passes from smoothed sums to sharp-cutoff sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/UnsmoothedSums.lean#L42-L93

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.norm_sum_le_of_smooth (b : ℕ → ℂ) {y h β : ℝ} (hy : 0 < y) (hh : 0 < h) (hβ0 : 0 ≤ β)
    (hβ : ∀ n ∈ Ioc ⌊y⌋₊ ⌊y + h⌋₊, ‖b n‖ ≤ β) :
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, b n‖
      ≤ ((y + h) * ‖smoothSum b (y + h)‖ + y * ‖smoothSum b y‖) / h + (h + 1) * β := by sorry
