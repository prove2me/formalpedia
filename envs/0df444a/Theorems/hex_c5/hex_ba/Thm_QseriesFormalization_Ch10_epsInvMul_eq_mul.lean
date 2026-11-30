-- Prove2me | Theorems.hex_c5.hex_ba.Thm_QseriesFormalization_Ch10_epsInvMul_eq_mul
-- name    : QseriesFormalization.Ch10.epsInvMul_eq_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:44:03.232938+00:00
-- url     : https://prove2.me/theorems/c5ba9850-cce0-5e21-a040-0447c0635dd4
-- title:
--   Ch10: eps Inv Mul eq mul
-- statement:
--   The Ch10 construction uses the eps Inv Mul eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L31-L32
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L31-L32

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsInvMul_eq_mul (x : PhiInt) : epsInvMul x = PhiInt.epsInv * x := by sorry
