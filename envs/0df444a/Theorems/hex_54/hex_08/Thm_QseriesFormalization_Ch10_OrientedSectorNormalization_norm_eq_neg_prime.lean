-- Prove2me | Theorems.hex_54.hex_08.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_norm_eq_neg_prime
-- name    : QseriesFormalization.Ch10.OrientedSectorNormalization.norm_eq_neg_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:59:07.105754+00:00
-- url     : https://prove2.me/theorems/5408a5f0-84e6-5aac-9208-836a0583e629
-- title:
--   Oriented Sector Normalization: norm eq neg prime
-- statement:
--   The Oriented Sector Normalization construction uses the norm eq neg prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L279-L286
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L279-L286

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.OrientedSectorNormalization.norm_eq_neg_prime
    {p : Nat} {x : PhiInt} {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c)
    (hnorm : PhiInt.norm x = -(p : Int)) :
    PhiInt.norm o.oriented = -(p : Int) := by sorry
