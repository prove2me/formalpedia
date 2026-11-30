-- Prove2me | Theorems.hex_75.hex_03.Thm_HsVirial_hardSphereTreeRegion_subset_flatDifferencePreimage
-- name    : HsVirial.hardSphereTreeRegion_subset_flatDifferencePreimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:52.851974+00:00
-- url     : https://prove2.me/theorems/75039957-8cb1-562d-8def-827588bd0263
-- title:
--   Hs Virial: hard Sphere Tree Region subset flat Difference Preimage
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Region subset flat Difference Preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L978-L989
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L978-L989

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

theorem HsVirial.hardSphereTreeRegion_subset_flatDifferencePreimage {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereTreeRegion T ⊆
      (fun r => hardSphereTreeFlatDifferenceLinearMap hT
        (hardSphereCoordinateEquiv k r)) ⁻¹'
        hardSphereFlatProductBallRegion (k - 1) := by sorry
