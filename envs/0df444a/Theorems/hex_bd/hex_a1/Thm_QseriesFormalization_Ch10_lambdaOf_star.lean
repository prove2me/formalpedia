-- Prove2me | Theorems.hex_bd.hex_a1.Thm_QseriesFormalization_Ch10_lambdaOf_star
-- name    : QseriesFormalization.Ch10.lambdaOf_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:11:40.644602+00:00
-- url     : https://prove2.me/theorems/bda1d002-0acf-5519-89e5-f3abd66bc674
-- title:
--   Ch10: lambda Of star
-- statement:
--   The Ch10 construction uses the lambda Of star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaReflection.lean#L25-L29
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaReflection.lean#L25-L29

import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.lambdaOf_star (x : PhiInt) (hx : toF4 x ≠ (0, 0)) :
    lambdaOf (PhiInt.star x) = 2 * lambdaOf x := by sorry
