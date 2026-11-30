-- Prove2me | Theorems.hex_60.hex_b1.Thm_LiCriterion_one_sub_inv_ne_zero
-- name    : LiCriterion.one_sub_inv_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:14.441717+00:00
-- url     : https://prove2.me/theorems/60b1a256-e571-4396-bb2f-058cc575a72f
-- title:
--   Li Criterion: one sub inv ne zero
-- statement:
--   The base attached to `ρ` is nonzero.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L70-L74
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L70-L74

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
set_option autoImplicit false
open LiCriterion
open Complex

theorem LiCriterion.one_sub_inv_ne_zero (ρ : NontrivialZero) : (1 : ℂ) - 1 / ρ.val ≠ 0 := by sorry
