-- Prove2me | Theorems.hex_8c.hex_e7.Thm_QseriesFormalization_Ch10_lambdaOf_neg
-- name    : QseriesFormalization.Ch10.lambdaOf_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:36:31.579136+00:00
-- url     : https://prove2.me/theorems/8ce77d78-f4b8-58ee-85d7-54299bba76fc
-- title:
--   Ch10: lambda Of neg
-- statement:
--   The Ch10 construction uses the lambda Of neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L54-L56
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean#L54-L56

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.lambdaOf_neg (x : PhiInt) : lambdaOf (-x) = lambdaOf x := by sorry
