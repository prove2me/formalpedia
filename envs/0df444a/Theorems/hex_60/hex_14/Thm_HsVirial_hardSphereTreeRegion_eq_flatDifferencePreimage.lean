-- Prove2me | Theorems.hex_60.hex_14.Thm_HsVirial_hardSphereTreeRegion_eq_flatDifferencePreimage
-- name    : HsVirial.hardSphereTreeRegion_eq_flatDifferencePreimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:24.425033+00:00
-- url     : https://prove2.me/theorems/60147226-3b6a-4e0a-a72b-048c639d1114
-- title:
--   Hs Virial: hard Sphere Tree Region eq flat Difference Preimage
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Region eq flat Difference Preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L104-L147
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L104-L147

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereTreeRegion_eq_flatDifferencePreimage {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereTreeRegion T =
      (fun r => hardSphereTreeFlatDifferenceLinearMap hT
        (hardSphereCoordinateEquiv k r)) ⁻¹'
        hardSphereFlatProductBallRegion (k - 1) := by sorry
