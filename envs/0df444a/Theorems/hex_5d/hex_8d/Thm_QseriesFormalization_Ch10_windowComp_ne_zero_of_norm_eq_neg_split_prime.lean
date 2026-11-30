-- Prove2me | Theorems.hex_5d.hex_8d.Thm_QseriesFormalization_Ch10_windowComp_ne_zero_of_norm_eq_neg_split_prime
-- name    : QseriesFormalization.Ch10.windowComp_ne_zero_of_norm_eq_neg_split_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:28:45.32445+00:00
-- url     : https://prove2.me/theorems/5d8d6154-85c2-552f-9dfe-b625a6baa93a
-- title:
--   Ch10: window Comp ne zero of norm eq neg split prime
-- statement:
--   The Ch10 construction uses the window Comp ne zero of norm eq neg split prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SectorNormalization.lean#L75-L83
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SectorNormalization.lean#L75-L83

import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Mathlib.Tactic
import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.windowComp_ne_zero_of_norm_eq_neg_split_prime
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int)) :
    windowComp x ≠ 0 := by sorry
