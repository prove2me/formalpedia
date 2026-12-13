-- Prove2me | Theorems.hex_76.hex_0e.Thm_ElliottHalberstam_block_const_le
-- name    : ElliottHalberstam.block_const_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:42:09.244856+00:00
-- url     : https://prove2.me/theorems/760e30f6-12f9-538c-a7f4-73da73dfa14e
-- title:
--   An elementary inequality for the size of one dyadic block
-- statement:
--   Let $m, n \ge 1$, $u, v > 0$, $q \ge 0$ be reals with $mn \le x$, $mv \le x$ and $nu \le x$. Then
--   $$\sqrt{8m + 5q^2 + 8}\,\sqrt{4n + 5q^2 + 8}\,\sqrt m\,\sqrt n \le 14x + \frac{9qx}{\sqrt v} + \frac{8qx}{\sqrt u} + 5q^2\sqrt x .$$
--
--   _Role:_ simplifies the bound for one dyadic block of the type II sum.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeIIEstimate.lean#L19-L70

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam

theorem ElliottHalberstam.block_const_le {m n x q u v : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m * n ≤ x)
    (hmv : m * v ≤ x) (hnu : n * u ≤ x) (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) :
    √(8 * m + 5 * q ^ 2 + 8) * √(4 * n + 5 * q ^ 2 + 8) * (√m * √n) ≤
      14 * x + 9 * q * x / √v + 8 * q * x / √u + 5 * q ^ 2 * √x := by sorry
