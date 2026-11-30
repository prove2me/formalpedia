-- Prove2me | Theorems.hex_a6.hex_6d.Thm_QseriesFormalization_Ch10_contributes_iff_oriented_mem_L
-- name    : QseriesFormalization.Ch10.contributes_iff_oriented_mem_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:01:52.640209+00:00
-- url     : https://prove2.me/theorems/a66d761d-a43a-5d12-9431-c85d275129a3
-- title:
--   Ch10: contributes iff oriented mem L
-- statement:
--   Source-faithful normalization lemma: a geometrically determined prime
--   class contributes exactly when its normalized, mod-five-oriented element lies
--   in the affine atom lattice.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L318-L332
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L318-L332

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.contributes_iff_oriented_mem_L
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c) :
    Contributes x c.toSectorCert ↔ InL o.oriented := by sorry
