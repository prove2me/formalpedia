-- Prove2me | Theorems.hex_7f.hex_09.Thm_LiCriterion_XiGrowth_exists_kernel_bound
-- name    : LiCriterion.XiGrowth.exists_kernel_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:09:11.833453+00:00
-- url     : https://prove2.me/theorems/7f0925a4-0121-4c90-97fb-a8f0d1fce65b
-- title:
--   Xi Growth: exists kernel bound
-- statement:
--   The even kernel at `a = 0` decays exponentially: there are `C, p > 0` with
--   `|Θ(x) - 1| ≤ C exp (-p x)` for every `x ≥ 1`.  Mathlib supplies the asymptotic; the content
--   here is upgrading it from `atTop` to all of `[1, ∞)` by compactness.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L77-L118
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L77-L118

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.exists_kernel_bound :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)) := by sorry
