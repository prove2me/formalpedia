-- Prove2me | Theorems.hex_a6.hex_1f.Thm_QseriesFormalization_Ch10_lambdaOf_epsInvMul_of_norm_eq_neg_split_prime
-- name    : QseriesFormalization.Ch10.lambdaOf_epsInvMul_of_norm_eq_neg_split_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:34:49.820747+00:00
-- url     : https://prove2.me/theorems/a61f3e0f-41be-5b52-9852-e5a1ed942553
-- title:
--   Ch10: lambda Of eps Inv Mul of norm eq neg split prime
-- statement:
--   The Ch10 construction uses the lambda Of eps Inv Mul of norm eq neg split prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L165-L175
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L165-L175

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.lambdaOf_epsInvMul_of_norm_eq_neg_split_prime
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int)) :
    lambdaOf (epsInvMul x) = lambdaOf x - 1 := by sorry
