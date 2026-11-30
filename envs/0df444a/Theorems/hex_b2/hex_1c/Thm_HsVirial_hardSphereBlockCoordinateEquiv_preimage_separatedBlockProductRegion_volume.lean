-- Prove2me | Theorems.hex_b2.hex_1c.Thm_HsVirial_hardSphereBlockCoordinateEquiv_preimage_separatedBlockProductRegion_volume
-- name    : HsVirial.hardSphereBlockCoordinateEquiv_preimage_separatedBlockProductRegion_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:14.963589+00:00
-- url     : https://prove2.me/theorems/b21c15d3-33e8-47c5-802e-81f0c861aa90
-- title:
--   Hs Virial: hard Sphere Block Coordinate Equiv preimage separated Block Product Region volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Block Coordinate Equiv preimage separated Block Product Region volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L858-L883
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L858-L883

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

theorem HsVirial.hardSphereBlockCoordinateEquiv_preimage_separatedBlockProductRegion_volume
    (m q : Nat) :
    (volume : Measure (Fin (m * 2 + q) → HSPosition 3)).real
        ((hardSphereBlockCoordinateEquiv m q) ⁻¹'
          hardSphereSeparatedBlockProductRegion m q) =
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q := by sorry
