-- Prove2me | Theorems.hex_70.hex_23.Thm_QseriesFormalization_Ch10_GeometricSectorCert_toSectorCert_reflected
-- name    : QseriesFormalization.Ch10.GeometricSectorCert.toSectorCert_reflected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:29:30.224613+00:00
-- url     : https://prove2.me/theorems/70231191-33c2-5e16-9ca9-430435b812c2
-- title:
--   Geometric Sector Cert: to Sector Cert reflected
-- statement:
--   The integral geometric reflection realizes the pre-existing finite sector
--   reflection exactly, not merely up to an unconstrained label.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_GeometricReflection.lean#L98-L108
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_GeometricReflection.lean#L98-L108

import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Mathlib.Tactic
import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.GeometricSectorCert.toSectorCert_reflected {x : PhiInt}
    (c : GeometricSectorCert x) :
    c.reflected.toSectorCert = reflectedSectorCert x c.toSectorCert := by sorry
