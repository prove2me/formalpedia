-- Prove2me | Theorems.hex_93.hex_91.Thm_QseriesFormalization_Ch10_lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime
-- name    : QseriesFormalization.Ch10.lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:59:13.230652+00:00
-- url     : https://prove2.me/theorems/9391adbd-c939-573f-a41d-2901473d70e1
-- title:
--   Ch10: lambda Of eps ZPow Mul of norm eq neg split prime
-- statement:
--   The finite logarithm shifts by the same integral unit exponent as the
--   geometric sector label.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L212-L225
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L212-L225

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int)) (m : Int) :
    lambdaOf (epsZPowMul m x) = lambdaOf x + (m : ZMod 3) := by sorry
