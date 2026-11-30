-- Prove2me | Theorems.hex_d0.hex_39.Thm_QseriesFormalization_Ch10_PrimeFinAtom_eq_right_of_left_not_contributes
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.eq_right_of_left_not_contributes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:29:11.994037+00:00
-- url     : https://prove2.me/theorems/d039a109-58c3-5f3c-84ee-3a29714a00d5
-- title:
--   Prime Fin Atom: eq right of left not contributes
-- statement:
--   The Prime Fin Atom construction uses the eq right of left not contributes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L79-L92
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L79-L92

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.PrimeFinAtom.eq_right_of_left_not_contributes
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10))
    (hleft : ¬ Contributes x c.toSectorCert)
    (a : PrimeFinAtom ((p - 1) / 10)) :
    a = right.atom := by sorry
