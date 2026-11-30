-- Prove2me | Theorems.hex_84.hex_ad.Thm_LiCriterion_XiGrowth_norm_f_modif_of_one_lt
-- name    : LiCriterion.XiGrowth.norm_f_modif_of_one_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:11:24.607923+00:00
-- url     : https://prove2.me/theorems/84ad668e-677b-4789-81bc-fef1beff2075
-- title:
--   Xi Growth: norm f modif of one lt
-- statement:
--   On `(1, ∞)` the modified kernel inherits the exponential decay of the theta kernel.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L138-L146
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L138-L146

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.norm_f_modif_of_one_lt {C p : ℝ}
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    {x : ℝ} (hx : 1 < x) : ‖PR.f_modif x‖ ≤ C * rexp (-(p * x)) := by sorry
