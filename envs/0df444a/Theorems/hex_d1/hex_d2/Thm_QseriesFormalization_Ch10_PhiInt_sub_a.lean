-- Prove2me | Theorems.hex_d1.hex_d2.Thm_QseriesFormalization_Ch10_PhiInt_sub_a
-- name    : QseriesFormalization.Ch10.PhiInt.sub_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:51:12.898159+00:00
-- url     : https://prove2.me/theorems/d1d2a62d-c413-4b7f-8811-44dd658a4ec7
-- title:
--   Phi Int: sub a
-- statement:
--   The Phi Int construction uses the sub a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L53-L53
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L53-L53

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt

theorem QseriesFormalization.Ch10.PhiInt.sub_a (x y : PhiInt) : (x - y).a = x.a - y.a := by sorry

attribute [defeq] QseriesFormalization.Ch10.PhiInt.sub_a
