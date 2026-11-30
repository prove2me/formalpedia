-- Prove2me | Theorems.hex_4c.hex_ba.Thm_QseriesFormalization_Ch10_abs_normForm_lt_two_mul_of_shortKernelVector
-- name    : QseriesFormalization.Ch10.abs_normForm_lt_two_mul_of_shortKernelVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:35:49.558712+00:00
-- url     : https://prove2.me/theorems/4cba4e77-7c50-5609-89df-f9f8c7685805
-- title:
--   Ch10: abs norm Form lt two mul of short Kernel Vector
-- statement:
--   The short-vector norm has absolute value strictly below twice the prime.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L194-L203
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L194-L203

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.abs_normForm_lt_two_mul_of_shortKernelVector
    {p : Nat} (hp : 0 < p) {t : ZMod p} (v : ShortKernelVector p t) :
    |v.x ^ 2 + v.x * v.y - v.y ^ 2| < 2 * (p : Int) := by sorry
