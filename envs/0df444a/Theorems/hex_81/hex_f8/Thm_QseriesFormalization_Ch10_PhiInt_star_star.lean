-- Prove2me | Theorems.hex_81.hex_f8.Thm_QseriesFormalization_Ch10_PhiInt_star_star
-- name    : QseriesFormalization.Ch10.PhiInt.star_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:03:38.557211+00:00
-- url     : https://prove2.me/theorems/81f87584-7c49-5461-ab28-c556b44fbe7a
-- title:
--   Phi Int: star star
-- statement:
--   The Phi Int construction uses the star star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L156-L157
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L156-L157

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.star_star (x : PhiInt) : star (star x) = x := by sorry
