-- Prove2me | Theorems.hex_c4.hex_40.Thm_QseriesFormalization_Ch10_windowComp_sq_zmod5_eq_one_of_norm_eq_neg_split_prime
-- name    : QseriesFormalization.Ch10.windowComp_sq_zmod5_eq_one_of_norm_eq_neg_split_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:30:44.507312+00:00
-- url     : https://prove2.me/theorems/c4402095-a1f6-4865-b248-7174e8dad262
-- title:
--   Ch10: window Comp sq zmod5 eq one of norm eq neg split prime
-- statement:
--   The Ch10 construction uses the window Comp sq zmod5 eq one of norm eq neg split prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L23-L35
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L23-L35

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.windowComp_sq_zmod5_eq_one_of_norm_eq_neg_split_prime
    {p : Nat} (hp10 : p % 10 = 1) {x : PhiInt}
    (hnorm : PhiInt.norm x = -(p : Int)) :
    ((windowComp x : Int) : ZMod 5) ^ 2 = 1 := by sorry
