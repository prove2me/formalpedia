-- Prove2me | Theorems.hex_58.hex_4b.Thm_LiCriterion_XiGrowth_norm_f_modif_of_lt_one
-- name    : LiCriterion.XiGrowth.norm_f_modif_of_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:11:16.040202+00:00
-- url     : https://prove2.me/theorems/584bb72d-9a64-4290-a987-c5496b7307a0
-- title:
--   Xi Growth: norm f modif of lt one
-- statement:
--   On `(0, 1)` the functional equation of the theta kernel converts the decay at `∞` into
--   decay at `0`: `‖f_modif x‖ ≤ C x^(-1/2) exp (-p/x)`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L150-L169
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L150-L169

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.norm_f_modif_of_lt_one {C p : ℝ}
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ‖PR.f_modif x‖ ≤ x ^ (-(1/2) : ℝ) * (C * rexp (-(p / x))) := by sorry
