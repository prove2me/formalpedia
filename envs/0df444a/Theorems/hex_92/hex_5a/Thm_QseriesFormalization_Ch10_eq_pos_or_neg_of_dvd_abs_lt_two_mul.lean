-- Prove2me | Theorems.hex_92.hex_5a.Thm_QseriesFormalization_Ch10_eq_pos_or_neg_of_dvd_abs_lt_two_mul
-- name    : QseriesFormalization.Ch10.eq_pos_or_neg_of_dvd_abs_lt_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:35:56.810132+00:00
-- url     : https://prove2.me/theorems/925a65de-8786-5613-9c43-17bd3d6c0eaf
-- title:
--   Ch10: eq pos or neg of dvd abs lt two mul
-- statement:
--   A nonzero multiple of `p` of size below `2p` is `p` or `-p`.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L206-L230
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L206-L230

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

theorem QseriesFormalization.Ch10.eq_pos_or_neg_of_dvd_abs_lt_two_mul
    {p : Nat} {q : Int} (hp : 0 < p) (hdiv : (p : Int) ∣ q)
    (hq : q ≠ 0) (hlt : |q| < 2 * (p : Int)) :
    q = (p : Int) ∨ q = -(p : Int) := by sorry
