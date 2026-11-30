-- Prove2me | Theorems.hex_88.hex_7b.Thm_QseriesFormalization_Ch10_exists_norm_one_quotient_of_same_normLine
-- name    : QseriesFormalization.Ch10.exists_norm_one_quotient_of_same_normLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:18:46.182643+00:00
-- url     : https://prove2.me/theorems/887b41c6-85a9-570d-afaa-fc3e1722bb41
-- title:
--   Ch10: exists norm one quotient of same norm Line
-- statement:
--   Same norm line means the two norm-prime elements differ by an integral
--   norm-one multiplier.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L235-L245
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L235-L245

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.exists_norm_one_quotient_of_same_normLine
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2) {x y : PhiInt}
    (hxnorm : PhiInt.norm x = -(p : Int))
    (hynorm : PhiInt.norm y = -(p : Int))
    (hline :
      (normLineMinus p t x = 0 ∧ normLineMinus p t y = 0) ∨
      (normLinePlus p t x = 0 ∧ normLinePlus p t y = 0)) :
    ∃ u : PhiInt, PhiInt.norm u = 1 ∧ y = u * x := by sorry
