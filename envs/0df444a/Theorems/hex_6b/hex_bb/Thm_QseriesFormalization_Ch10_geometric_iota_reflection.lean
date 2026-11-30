-- Prove2me | Theorems.hex_6b.hex_bb.Thm_QseriesFormalization_Ch10_geometric_iota_reflection
-- name    : QseriesFormalization.Ch10.geometric_iota_reflection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:27:35.689356+00:00
-- url     : https://prove2.me/theorems/6bbb1d4e-590a-5b9c-9b8e-9e320e6c880f
-- title:
--   Ch10: geometric iota reflection
-- statement:
--   The Ch10 construction uses the geometric iota reflection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L23-L32
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L23-L32

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.geometric_iota_reflection
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    iotaCert (PhiInt.star x) c.reflected.toSectorCert =
      -iotaCert x c.toSectorCert - 1 := by sorry
