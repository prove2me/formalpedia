-- Prove2me | Theorems.hex_d1.hex_4b.Thm_QseriesFormalization_Ch10_PrimeFinAtom_eq_left_of_right_not_contributes
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.eq_left_of_right_not_contributes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:29:09.248126+00:00
-- url     : https://prove2.me/theorems/d14b533f-45b6-5d76-aa16-de73a55d4833
-- title:
--   Prime Fin Atom: eq left of right not contributes
-- statement:
--   The Prime Fin Atom construction uses the eq left of right not contributes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L61-L77
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L61-L77

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.PrimeFinAtom.eq_left_of_right_not_contributes
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected)
    (left : PrimeClassAtom x ((p - 1) / 10))
    (hright : ¬ Contributes (PhiInt.star x) c.reflected.toSectorCert)
    (a : PrimeFinAtom ((p - 1) / 10)) :
    a = left.atom := by sorry
