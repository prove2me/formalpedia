-- Prove2me | Theorems.hex_79.hex_7d.Thm_QseriesFormalization_Ch10_iota_reflection
-- name    : QseriesFormalization.Ch10.iota_reflection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:45:07.344457+00:00
-- url     : https://prove2.me/theorems/797da5f8-af18-4294-9df6-de4b12c9a6da
-- title:
--   Ch10: iota reflection
-- statement:
--   The Ch10 construction uses the iota reflection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaReflection.lean#L31-L37
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaReflection.lean#L31-L37

import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.iota_reflection (x : PhiInt) (c : SectorCert x) (hx : toF4 x ≠ (0, 0)) :
    iotaCert (PhiInt.star x) (reflectedSectorCert x c) = -iotaCert x c - 1 := by sorry
