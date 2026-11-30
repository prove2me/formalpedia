-- Prove2me | Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
-- name    : QseriesFormalization.Ch10.norm_epsInvNatMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:43:13.310586+00:00
-- url     : https://prove2.me/theorems/b6dcbdf3-6dd8-529e-a313-140a12b38e32
-- title:
--   Ch10: norm eps Inv Nat Mul
-- statement:
--   The Ch10 construction uses the norm eps Inv Nat Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L61-L65
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L61-L65

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.norm_epsInvNatMul (n : Nat) (x : PhiInt) :
    PhiInt.norm (epsInvNatMul n x) = PhiInt.norm x := by sorry
