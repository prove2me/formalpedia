-- Prove2me | Theorems.hex_53.hex_21.Thm_HsVirial_hardSpherePairCoordinateEquiv_preimage_flatProductBallRegion
-- name    : HsVirial.hardSpherePairCoordinateEquiv_preimage_flatProductBallRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:29.110979+00:00
-- url     : https://prove2.me/theorems/532143b1-63d5-52a0-8df7-6d537cab85b3
-- title:
--   Hs Virial: hard Sphere Pair Coordinate Equiv preimage flat Product Ball Region
-- statement:
--   The Hs Virial construction uses the hard Sphere Pair Coordinate Equiv preimage flat Product Ball Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L441-L468
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L441-L468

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

theorem HsVirial.hardSpherePairCoordinateEquiv_preimage_flatProductBallRegion :
    hardSpherePairCoordinateEquiv ⁻¹'
        hardSphereFlatProductBallRegion 2 =
      ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1 := by sorry
