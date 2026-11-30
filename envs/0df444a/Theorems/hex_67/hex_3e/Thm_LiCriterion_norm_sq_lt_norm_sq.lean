-- Prove2me | Theorems.hex_67.hex_3e.Thm_LiCriterion_norm_sq_lt_norm_sq
-- name    : LiCriterion.norm_sq_lt_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:16:51.627787+00:00
-- url     : https://prove2.me/theorems/673efb74-50aa-5913-a59d-1316b60aafae
-- title:
--   Li Criterion: norm sq lt norm sq
-- statement:
--   Helper: squaring preserves `<` for nonnegative reals.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L82-L94
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/MobiusMap.lean#L82-L94

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
set_option autoImplicit false
open LiCriterion
open Complex Real

theorem LiCriterion.norm_sq_lt_norm_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a ^ 2 < b ^ 2 := by sorry
