-- Prove2me | Theorems.hex_a1.hex_16.Thm_HsVirial_hardSphereReindexedBlockCoordinateEquiv_preimage_separatedBlockProductRegion_volume
-- name    : HsVirial.hardSphereReindexedBlockCoordinateEquiv_preimage_separatedBlockProductRegion_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:35.462195+00:00
-- url     : https://prove2.me/theorems/a116aa39-b394-5f3e-b078-d3d396778996
-- title:
--   Hs Virial: hard Sphere Reindexed Block Coordinate Equiv preimage separated Block Product Region volume
-- statement:
--   The Hs Virial construction uses the hard Sphere Reindexed Block Coordinate Equiv preimage separated Block Product Region volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L914-L939
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L914-L939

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

theorem HsVirial.hardSphereReindexedBlockCoordinateEquiv_preimage_separatedBlockProductRegion_volume
    {n m q : Nat} (e : Fin (m * 2 + q) ≃ Fin n) :
    (volume : Measure (Fin n → HSPosition 3)).real
        ((hardSphereReindexedBlockCoordinateEquiv e) ⁻¹'
          hardSphereSeparatedBlockProductRegion m q) =
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q := by sorry
