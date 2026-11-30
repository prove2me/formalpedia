-- Prove2me | Theorems.hex_c5.hex_5f.Thm_QseriesFormalization_Ch10_toF4_star_as_frobenius
-- name    : QseriesFormalization.Ch10.toF4_star_as_frobenius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:09:53.916072+00:00
-- url     : https://prove2.me/theorems/c55f832c-ebd3-56d6-bc6f-ae0d30581b8b
-- title:
--   Ch10: to F4 star as frobenius
-- statement:
--   The Ch10 construction uses the to F4 star as frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaReflection.lean#L20-L23
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaReflection.lean#L20-L23

import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.toF4_star_as_frobenius (x : PhiInt) :
    toF4 (PhiInt.star x) = ((toF4 x).1 + (toF4 x).2, (toF4 x).2) := by sorry
