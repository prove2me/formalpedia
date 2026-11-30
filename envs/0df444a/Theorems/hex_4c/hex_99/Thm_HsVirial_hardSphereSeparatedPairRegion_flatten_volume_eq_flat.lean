-- Prove2me | Theorems.hex_4c.hex_99.Thm_HsVirial_hardSphereSeparatedPairRegion_flatten_volume_eq_flat
-- name    : HsVirial.hardSphereSeparatedPairRegion_flatten_volume_eq_flat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:03.684232+00:00
-- url     : https://prove2.me/theorems/4c99a58b-be4e-5068-8373-e9548dfe2d1e
-- title:
--   Hs Virial: hard Sphere Separated Pair Region flatten volume eq flat
-- statement:
--   The Hs Virial construction uses the hard Sphere Separated Pair Region flatten volume eq flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L522-L527
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L522-L527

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

theorem HsVirial.hardSphereSeparatedPairRegion_flatten_volume_eq_flat :
    (volume : Measure (Fin 2 × Fin 3 → ℝ)).real
        (hardSpherePairCoordinateEquiv '' hardSphereSeparatedPairRegion) =
      (volume : Measure (Fin 2 × Fin 3 → ℝ)).real
        hardSphereSeparatedPairFlatRegion := by sorry
