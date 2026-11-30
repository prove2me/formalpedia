-- Prove2me | Theorems.hex_5b.hex_43.Thm_QseriesFormalization_Ch10_PrimeClassAtom_ne_of_conjugate_classes
-- name    : QseriesFormalization.Ch10.PrimeClassAtom.ne_of_conjugate_classes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:26:33.791388+00:00
-- url     : https://prove2.me/theorems/5b43e901-de0a-56c6-8c1b-bcb48174fbe7
-- title:
--   Prime Class Atom: ne of conjugate classes
-- statement:
--   The Prime Class Atom construction uses the ne of conjugate classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L114-L124
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L114-L124

import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Mathlib.Tactic
import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.PrimeClassAtom.ne_of_conjugate_classes
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hx : PhiInt.norm x = -(p : Int))
    (left : PrimeClassAtom x ((p - 1) / 10))
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10)) :
    left.atom ≠ right.atom := by sorry
