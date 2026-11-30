-- Prove2me | Theorems.hex_66.hex_83.Thm_QseriesFormalization_Ch10_inACone_iff_coordinate_signs
-- name    : QseriesFormalization.Ch10.inACone_iff_coordinate_signs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:05:43.334846+00:00
-- url     : https://prove2.me/theorems/668376a8-4011-5a6e-bc7c-53848ff253df
-- title:
--   Ch10: in ACone iff coordinate signs
-- statement:
--   The Ch10 construction uses the in ACone iff coordinate signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ConeRecognition.lean#L52-L57
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ConeRecognition.lean#L52-L57

import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.inACone_iff_coordinate_signs (k r : Int) :
    InACone k r ↔
      1 ≤ Tr (beta k r) ∧ 1 ≤ windowComp (beta k r) := by sorry
