-- Prove2me | Theorems.hex_8e.hex_08.Thm_QseriesFormalization_Ch10_epsInvNatMul_eq_pow_mul
-- name    : QseriesFormalization.Ch10.epsInvNatMul_eq_pow_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:25:11.16615+00:00
-- url     : https://prove2.me/theorems/8e088fd9-7a6b-5cc9-bfe6-81a4fc761fd5
-- title:
--   Ch10: eps Inv Nat Mul eq pow mul
-- statement:
--   The Ch10 construction uses the eps Inv Nat Mul eq pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L249-L256
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L249-L256

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsInvNatMul_eq_pow_mul (n : Nat) (x : PhiInt) :
    epsInvNatMul n x = ((((epsUnit⁻¹) ^ n : PhiIntˣ) : PhiInt) * x) := by sorry
