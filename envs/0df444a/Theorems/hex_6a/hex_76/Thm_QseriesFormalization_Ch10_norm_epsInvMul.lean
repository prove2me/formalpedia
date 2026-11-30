-- Prove2me | Theorems.hex_6a.hex_76.Thm_QseriesFormalization_Ch10_norm_epsInvMul
-- name    : QseriesFormalization.Ch10.norm_epsInvMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:48:49.53769+00:00
-- url     : https://prove2.me/theorems/6a76b6e8-e6b1-5d2a-848d-e576a8d891ca
-- title:
--   Ch10: norm eps Inv Mul
-- statement:
--   The Ch10 construction uses the norm eps Inv Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L51-L53
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L51-L53

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.norm_epsInvMul (x : PhiInt) :
    PhiInt.norm (epsInvMul x) = PhiInt.norm x := by sorry
