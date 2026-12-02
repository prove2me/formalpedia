-- Prove2me | Theorems.hex_6b.hex_f7.Thm_LL_DerivMainGrid1201_deriv_main_part_grid_le_1
-- name    : LL_DerivMainGrid1201.deriv_main_part_grid_le_1
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T05:54:49.771377+00:00
-- url     : https://prove2.me/theorems/6bf7ec64-b3f6-5f45-97e2-c24397f15a70
-- title:
--   $|M'(z)| \le 9/10$ at $z = 21/20 + \tfrac32 i$
-- statement:
--   Let $z = 21/20 + \tfrac32 i$. Then $\left| \sum_{n=1}^{10} \frac{1 - (z-1)\log n}{n^{z}} - 10^{1-z}\log 10 \right| \le \frac{9}{10}$, with principal branch powers and logarithms.
-- source:
--   Lab decomposition of the zeta bounds in H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897

import Mathlib

open Real Complex

namespace LL_DerivMainGrid1201
theorem deriv_main_part_grid_le_1 (z : ℂ) (hz : z = ((21 / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) :
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (z - 1) * Complex.log n) / (n : ℂ) ^ z) -
        (10 : ℂ) ^ (1 - z) * Complex.log 10‖ ≤ 9 / 10 := by sorry
end LL_DerivMainGrid1201
