-- Prove2me | Theorems.hex_d2.hex_33.Thm_LiCriterion_norm_core_le_const_mul_norm_sub_one_sq
-- name    : LiCriterion.norm_core_le_const_mul_norm_sub_one_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:17:01.458603+00:00
-- url     : https://prove2.me/theorems/d233747f-7e69-42bf-a24c-3ab6b1ab417e
-- title:
--   Li Criterion: norm core le const mul norm sub one sq
-- statement:
--   Norm bound for the genus-1 paired core term.
--
--   If `w` lies within `1/2` of `1`, then `‖core m w‖` is `O(‖w-1‖^2)` with an explicit constant.
--   This is the estimate used to make the Li zero-sum summable after pairing zeros.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L112-L156
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOne.lean#L112-L156

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
set_option autoImplicit false
open scoped BigOperators
open LiCriterion
noncomputable section

theorem LiCriterion.norm_core_le_const_mul_norm_sub_one_sq (m : ℕ) {w : ℂ} (hw : ‖w - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖core m w‖ ≤ ((2 : ℝ) ^ m) * (∑ i ∈ Finset.range m, ((3 / 2 : ℝ) ^ i)) ^ 2 * ‖w - 1‖ ^ 2 := by sorry
