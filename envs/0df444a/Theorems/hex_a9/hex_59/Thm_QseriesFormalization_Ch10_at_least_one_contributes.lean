-- Prove2me | Theorems.hex_a9.hex_59.Thm_QseriesFormalization_Ch10_at_least_one_contributes
-- name    : QseriesFormalization.Ch10.at_least_one_contributes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:53:26.290132+00:00
-- url     : https://prove2.me/theorems/a9599653-5952-42c0-a223-f6d5680adac3
-- title:
--   Ch10: at least one contributes
-- statement:
--   The Ch10 construction uses the at least one contributes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_BadClass.lean#L41-L49
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_BadClass.lean#L41-L49

import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.at_least_one_contributes
    (x : PhiInt) (c : SectorCert x) (hx : toF4 x ≠ (0, 0)) :
    Contributes x c ∨ Contributes (PhiInt.star x) (reflectedSectorCert x c) := by sorry
