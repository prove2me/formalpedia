-- Prove2me | Theorems.hex_9f.hex_f0.Thm_HsVirial_hardSpherePairCoordinateEquiv_image_separatedPairRegion
-- name    : HsVirial.hardSpherePairCoordinateEquiv_image_separatedPairRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:34.413973+00:00
-- url     : https://prove2.me/theorems/9ff04ac4-1313-58b9-a98a-f07a73259da0
-- title:
--   Hs Virial: hard Sphere Pair Coordinate Equiv image separated Pair Region
-- statement:
--   The Hs Virial construction uses the hard Sphere Pair Coordinate Equiv image separated Pair Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L477-L510
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L477-L510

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

theorem HsVirial.hardSpherePairCoordinateEquiv_image_separatedPairRegion :
    hardSpherePairCoordinateEquiv '' hardSphereSeparatedPairRegion =
      hardSphereSeparatedPairFlatRegion := by sorry
