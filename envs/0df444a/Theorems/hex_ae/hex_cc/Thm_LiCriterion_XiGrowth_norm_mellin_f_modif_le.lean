-- Prove2me | Theorems.hex_ae.hex_cc.Thm_LiCriterion_XiGrowth_norm_mellin_f_modif_le
-- name    : LiCriterion.XiGrowth.norm_mellin_f_modif_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:14:32.647902+00:00
-- url     : https://prove2.me/theorems/aeccf498-e14d-4f55-ad27-dbc55c01a063
-- title:
--   Xi Growth: norm mellin f modif le
-- statement:
--   **The Mellin bound.**  The Mellin transform of the modified theta kernel is bounded by an
--   explicit expression in `Re w` alone.  No growth bound for `ζ` enters: the decay of the theta
--   kernel at `∞`, transported to `0` by the functional equation, is the whole input.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L265-L329
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L265-L329

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.norm_mellin_f_modif_le {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x))) (w : ℂ) :
    ‖mellin PR.f_modif w‖ ≤
      C * rexp (max (3/2 - w.re) 0 * Real.log (max (3/2 - w.re) 0 / p))
      + C * rexp (max (w.re - 1) 0 * Real.log (max (w.re - 1) 0 / (p/2))) * (2/p) := by sorry
