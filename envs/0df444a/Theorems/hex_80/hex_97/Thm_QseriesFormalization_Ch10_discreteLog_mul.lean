-- Prove2me | Theorems.hex_80.hex_97.Thm_QseriesFormalization_Ch10_discreteLog_mul
-- name    : QseriesFormalization.Ch10.discreteLog_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:20:19.819555+00:00
-- url     : https://prove2.me/theorems/8097f974-6362-59b9-b058-189e5cb8b0af
-- title:
--   Ch10: discrete Log mul
-- statement:
--   The Ch10 construction uses the discrete Log mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L93-L96
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean#L93-L96

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.discreteLog_mul (x y : PhiInt)
    (hx : toF4 x ≠ (0, 0)) (hy : toF4 y ≠ (0, 0)) :
    discreteLog (toF4 (x * y)) = discreteLog (toF4 x) + discreteLog (toF4 y) := by sorry
