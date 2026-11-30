-- Prove2me | Theorems.hex_a7.hex_91.Thm_HsVirial_hardSpherePairCoordinateEquiv_apply_one
-- name    : HsVirial.hardSpherePairCoordinateEquiv_apply_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:05.3307+00:00
-- url     : https://prove2.me/theorems/a7910a8c-1c32-47b7-936c-24dcf5bc5962
-- title:
--   Hs Virial: hard Sphere Pair Coordinate Equiv apply one
-- statement:
--   The Hs Virial construction uses the hard Sphere Pair Coordinate Equiv apply one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L419-L423
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L419-L423

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSpherePairCoordinateEquiv_apply_one
    (p : HSPosition 3 × HSPosition 3) (a : Fin 3) :
    hardSpherePairCoordinateEquiv p (1, a) = p.2.ofLp a := by sorry
