-- Prove2me | Theorems.hex_c5.hex_7c.Thm_LiCriterion_XiGrowth_integrand_le_of_mem_Ioc
-- name    : LiCriterion.XiGrowth.integrand_le_of_mem_Ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:12:01.933746+00:00
-- url     : https://prove2.me/theorems/c57c0a2d-a82b-562a-9f09-9242b032ccf9
-- title:
--   Xi Growth: integrand le of mem Ioc
-- statement:
--   Pointwise bound for the Mellin integrand on `(0, 1]`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L174-L221
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L174-L221

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.integrand_le_of_mem_Ioc {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    (w : ℂ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ ≤
      C * rexp (max (3/2 - w.re) 0 * Real.log (max (3/2 - w.re) 0 / p)) := by sorry
