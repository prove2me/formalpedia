-- Prove2me | Theorems.hex_4e.hex_d1.Thm_ElliottHalberstam_norm_sum_mul_le_abel_aux
-- name    : ElliottHalberstam.norm_sum_mul_le_abel_aux
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:19.900205+00:00
-- url     : https://prove2.me/theorems/4ed1a7c6-22f9-53d9-b557-2e638ea4cc78
-- title:
--   Abel's inequality
-- statement:
--   Let $c, g : \mathbb{N} \to \mathbb{C}$, $B \in \mathbb{R}$ and $a \le b$. If $\big|\sum_{a \le n < m} c(n)\big| \le B$ for all $a \le m \le b$, then
--   $$\Big|\sum_{a \le n < b} c(n)g(n)\Big| \le B\Big(|g(b)| + \sum_{a \le n < b}|g(n+1) - g(n)|\Big).$$
--
--   _Role:_ summation by parts with bounded partial sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelWalfiszChar.lean#L30-L40

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.norm_sum_mul_le_abel_aux (c g : ℕ → ℂ) (B : ℝ) (a b : ℕ) (hab : a ≤ b)
    (hB : ∀ m, a ≤ m → m ≤ b → ‖∑ n ∈ Ico a m, c n‖ ≤ B) :
    ‖∑ n ∈ Ico a b, c n * g n‖ ≤ B * (‖g b‖ + ∑ n ∈ Ico a b, ‖g (n + 1) - g n‖) := by sorry
