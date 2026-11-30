-- Prove2me | Theorems.hex_a7.hex_e4.Thm_QseriesFormalization_Ch10_exists_prime_cone_atom_of_contributes
-- name    : QseriesFormalization.Ch10.exists_prime_cone_atom_of_contributes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:20.021838+00:00
-- url     : https://prove2.me/theorems/a7e44870-8f8e-513f-bc41-c4a1cde3bbcb
-- title:
--   Ch10: exists prime cone atom of contributes
-- statement:
--   A good geometric iota class produces an actual cone atom at the prime
--   coefficient level.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L344-L365
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L344-L365

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.exists_prime_cone_atom_of_contributes
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c)
    (hcontrib : Contributes x c.toSectorCert) :
    ∃ k r : Int,
      beta k r = o.oriented ∧ InCones k r ∧
        E k r = ((p - 1) / 10 : Nat) := by sorry
