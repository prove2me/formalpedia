-- Prove2me | Theorems.hex_56.hex_f2.Thm_QseriesFormalization_Ch10_not_sameIdeal_star_of_norm_eq_neg_prime
-- name    : QseriesFormalization.Ch10.not_sameIdeal_star_of_norm_eq_neg_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:23:44.328163+00:00
-- url     : https://prove2.me/theorems/56f2847a-ed35-5bd6-bf11-6f6795f6b9dc
-- title:
--   Ch10: not same Ideal star of norm eq neg prime
-- statement:
--   The two conjugate norm-prime elements represent distinct unit orbits.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L103-L112
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L103-L112

import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Mathlib.Tactic
import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.not_sameIdeal_star_of_norm_eq_neg_prime
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hx : PhiInt.norm x = -(p : Int)) :
    ¬ sameIdeal x (PhiInt.star x) := by sorry
