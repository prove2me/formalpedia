-- Prove2me | Theorems.hex_66.hex_4a.Thm_LiCriterion_norm_sq_diff
-- name    : LiCriterion.norm_sq_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:07:00.514497+00:00
-- url     : https://prove2.me/theorems/664a56d2-c535-464c-aff6-2c349cc007d0
-- title:
--   Li Criterion: norm sq diff
-- statement:
--   Helper: norm squared of complex difference.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L32-L35
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L32-L35

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
set_option autoImplicit false
open LiCriterion
open Complex Real

theorem LiCriterion.norm_sq_diff (z w : ℂ) : ‖z - w‖ ^ 2 = (z - w).re ^ 2 + (z - w).im ^ 2 := by sorry
