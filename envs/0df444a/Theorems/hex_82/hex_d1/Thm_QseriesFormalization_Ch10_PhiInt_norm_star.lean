-- Prove2me | Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
-- name    : QseriesFormalization.Ch10.PhiInt.norm_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:44:28.156127+00:00
-- url     : https://prove2.me/theorems/82d16cac-8e1d-567d-867a-411ff9032da8
-- title:
--   Phi Int: norm star
-- statement:
--   The Phi Int construction uses the norm star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L177-L178
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L177-L178

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.norm_star (x : PhiInt) : norm (star x) = norm x := by sorry
