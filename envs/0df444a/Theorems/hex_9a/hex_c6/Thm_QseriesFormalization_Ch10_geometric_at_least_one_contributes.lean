-- Prove2me | Theorems.hex_9a.hex_c6.Thm_QseriesFormalization_Ch10_geometric_at_least_one_contributes
-- name    : QseriesFormalization.Ch10.geometric_at_least_one_contributes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:14:20.245155+00:00
-- url     : https://prove2.me/theorems/9ac64def-8548-5e28-8341-14f31f994490
-- title:
--   Ch10: geometric at least one contributes
-- statement:
--   The Ch10 construction uses the geometric at least one contributes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L191-L201
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L191-L201

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.geometric_at_least_one_contributes
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    Contributes x c.toSectorCert ∨
      Contributes (PhiInt.star x) c.reflected.toSectorCert := by sorry
