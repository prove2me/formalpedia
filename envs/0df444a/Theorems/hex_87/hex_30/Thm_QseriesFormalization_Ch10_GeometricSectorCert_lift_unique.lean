-- Prove2me | Theorems.hex_87.hex_30.Thm_QseriesFormalization_Ch10_GeometricSectorCert_lift_unique
-- name    : QseriesFormalization.Ch10.GeometricSectorCert.lift_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:21.094129+00:00
-- url     : https://prove2.me/theorems/87304a88-e352-5bd3-84ab-79959c28df02
-- title:
--   Geometric Sector Cert: lift unique
-- statement:
--   The integral lift is determined uniquely by the strict signed fundamental
--   window.  This turns `GeometricSectorCert` into data with proof-irrelevant
--   choice, rather than a relabelled arbitrary `SectorCert`.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SectorNormalization.lean#L255-L267
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SectorNormalization.lean#L255-L267

import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Mathlib.Tactic
import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.GeometricSectorCert.lift_unique {x : PhiInt}
    (c d : GeometricSectorCert x) : c.lift = d.lift := by sorry
