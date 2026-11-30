-- Prove2me | Theorems.hex_5c.hex_a3.Thm_LiCriterion_XiGrowth_bnd_mono
-- name    : LiCriterion.XiGrowth.bnd_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:16:36.090254+00:00
-- url     : https://prove2.me/theorems/5ca3e872-4fdf-48f8-9655-9df0a955d202
-- title:
--   Xi Growth: bnd mono
-- statement:
--   The majorant is monotone in the radius.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L364-L376
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/XiGrowth.lean#L364-L376

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology

theorem LiCriterion.XiGrowth.bnd_mono {C p : ℝ} (hC : 0 < C) (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    bnd C p a ≤ bnd C p b := by sorry
