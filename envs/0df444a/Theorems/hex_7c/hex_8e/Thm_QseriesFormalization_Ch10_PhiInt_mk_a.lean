-- Prove2me | Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
-- name    : QseriesFormalization.Ch10.PhiInt.mk_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:56:50.71123+00:00
-- url     : https://prove2.me/theorems/7c8ed3ec-12d4-5841-9828-8da49636ec30
-- title:
--   Phi Int: mk a
-- statement:
--   The Phi Int construction uses the mk a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L57-L57
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L57-L57

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.mk_a (a b : Int) : (PhiInt.mk a b).a = a := by sorry

attribute [defeq] QseriesFormalization.Ch10.PhiInt.mk_a
