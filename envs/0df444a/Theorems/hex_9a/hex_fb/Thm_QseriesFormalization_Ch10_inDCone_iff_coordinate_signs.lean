-- Prove2me | Theorems.hex_9a.hex_fb.Thm_QseriesFormalization_Ch10_inDCone_iff_coordinate_signs
-- name    : QseriesFormalization.Ch10.inDCone_iff_coordinate_signs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:05:47.987944+00:00
-- url     : https://prove2.me/theorems/9afbc1ec-8e46-5647-8118-9f1a2ba0e8a5
-- title:
--   Ch10: in DCone iff coordinate signs
-- statement:
--   The Ch10 construction uses the in DCone iff coordinate signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ConeRecognition.lean#L59-L64
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ConeRecognition.lean#L59-L64

import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.inDCone_iff_coordinate_signs (k r : Int) :
    InDCone k r ↔
      Tr (beta k r) ≤ -1 ∧ windowComp (beta k r) ≤ -1 := by sorry
