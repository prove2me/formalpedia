-- Prove2me | Theorems.hex_b7.hex_ce.Thm_LiCriterion_one_half_le_norm_of_norm_sub_one_le_half
-- name    : LiCriterion.one_half_le_norm_of_norm_sub_one_le_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:39:23.145883+00:00
-- url     : https://prove2.me/theorems/b7ce9934-cd0b-5326-b4d4-beb7ff36d690
-- title:
--   Li Criterion: one half le norm of norm sub one le half
-- statement:
--   If `‖w - 1‖ ≤ 1/2` then `1/2 ≤ ‖w‖`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L73-L82
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L73-L82

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section

theorem LiCriterion.one_half_le_norm_of_norm_sub_one_le_half {w : ℂ} (hw : ‖w - 1‖ ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖w‖ := by sorry
