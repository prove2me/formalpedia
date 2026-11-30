-- Prove2me | Theorems.hex_58.hex_a3.Thm_QseriesFormalization_Ch10_inCones_iff_coordinate_signs
-- name    : QseriesFormalization.Ch10.inCones_iff_coordinate_signs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:01:34.900926+00:00
-- url     : https://prove2.me/theorems/58a347a8-f26d-59f3-893f-38d76dbe2b01
-- title:
--   Ch10: in Cones iff coordinate signs
-- statement:
--   The Ch10 construction uses the in Cones iff coordinate signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ConeRecognition.lean#L66-L71
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ConeRecognition.lean#L66-L71

import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.inCones_iff_coordinate_signs (k r : Int) :
    InCones k r ↔
      (1 ≤ Tr (beta k r) ∧ 1 ≤ windowComp (beta k r)) ∨
      (Tr (beta k r) ≤ -1 ∧ windowComp (beta k r) ≤ -1) := by sorry
