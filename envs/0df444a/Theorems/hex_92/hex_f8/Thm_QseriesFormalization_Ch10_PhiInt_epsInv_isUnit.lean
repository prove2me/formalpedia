-- Prove2me | Theorems.hex_92.hex_f8.Thm_QseriesFormalization_Ch10_PhiInt_epsInv_isUnit
-- name    : QseriesFormalization.Ch10.PhiInt.epsInv_isUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:13:08.342125+00:00
-- url     : https://prove2.me/theorems/92f897ea-8ce1-49ca-8179-ae32eeb3c0f2
-- title:
--   Phi Int: eps Inv is Unit
-- statement:
--   The Phi Int construction uses the eps Inv is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L205-L206
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PhiIntBridge.lean#L205-L206

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.epsInv_isUnit : IsUnit epsInv := by sorry
