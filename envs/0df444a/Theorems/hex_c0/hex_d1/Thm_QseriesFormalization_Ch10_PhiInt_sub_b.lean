-- Prove2me | Theorems.hex_c0.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_sub_b
-- name    : QseriesFormalization.Ch10.PhiInt.sub_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:51:09.803062+00:00
-- url     : https://prove2.me/theorems/c0d1595c-9621-41e8-95dc-8cfe0374b198
-- title:
--   Phi Int: sub b
-- statement:
--   The Phi Int construction uses the sub b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L54-L54
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L54-L54

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.sub_b (x y : PhiInt) : (x - y).b = x.b - y.b := by sorry

attribute [defeq] QseriesFormalization.Ch10.PhiInt.sub_b
