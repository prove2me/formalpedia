-- Prove2me | Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
-- name    : QseriesFormalization.Ch10.PhiInt.mk_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:56:54.475847+00:00
-- url     : https://prove2.me/theorems/8ec914b5-e560-5042-b0dc-cbef0b959ed7
-- title:
--   Phi Int: mk b
-- statement:
--   The Phi Int construction uses the mk b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L58-L58
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L58-L58

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.mk_b (a b : Int) : (PhiInt.mk a b).b = b := by sorry

attribute [defeq] QseriesFormalization.Ch10.PhiInt.mk_b
