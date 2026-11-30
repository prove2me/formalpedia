-- Prove2me | Theorems.hex_56.hex_f6.Thm_LiCriterion_XiGrowth_integrand_le_of_mem_Ioi
-- name    : LiCriterion.XiGrowth.integrand_le_of_mem_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:14:23.967988+00:00
-- url     : https://prove2.me/theorems/56f65e8a-753b-47b9-a901-e38245cf2b81
-- title:
--   Xi Growth: integrand le of mem Ioi
-- statement:
--   Pointwise bound for the Mellin integrand on `(1, ∞)`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L224-L260
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L224-L260

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.integrand_le_of_mem_Ioi {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x)))
    (w : ℂ) {x : ℝ} (hx : x ∈ Ioi (1:ℝ)) :
    ‖(x : ℂ) ^ (w - 1) • PR.f_modif x‖ ≤
      C * rexp (max (w.re - 1) 0 * Real.log (max (w.re - 1) 0 / (p/2))) * rexp (-(p/2 * x)) := by sorry
