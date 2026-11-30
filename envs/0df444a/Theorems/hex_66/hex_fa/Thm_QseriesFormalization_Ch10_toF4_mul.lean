-- Prove2me | Theorems.hex_66.hex_fa.Thm_QseriesFormalization_Ch10_toF4_mul
-- name    : QseriesFormalization.Ch10.toF4_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:20:13.84687+00:00
-- url     : https://prove2.me/theorems/66fa76ef-b955-4d84-b451-e2d9377d2c17
-- title:
--   Ch10: to F4 mul
-- statement:
--   The Ch10 construction uses the to F4 mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L77-L84
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L77-L84

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.toF4_mul (x y : PhiInt) : toF4 (x * y) = f4mul (toF4 x) (toF4 y) := by sorry
