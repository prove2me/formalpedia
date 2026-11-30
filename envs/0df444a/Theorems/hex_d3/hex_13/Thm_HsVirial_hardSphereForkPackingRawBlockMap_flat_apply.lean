-- Prove2me | Theorems.hex_d3.hex_13.Thm_HsVirial_hardSphereForkPackingRawBlockMap_flat_apply
-- name    : HsVirial.hardSphereForkPackingRawBlockMap_flat_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:48:58.81143+00:00
-- url     : https://prove2.me/theorems/d31308be-756b-52c9-b7a0-08b9ab547c26
-- title:
--   Hs Virial: hard Sphere Fork Packing Raw Block Map flat apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Raw Block Map flat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L457-L473
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L457-L473

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingRawBlockMap_flat_apply {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (r : HardSphereConfiguration k 3)
    (i : Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP)) :
    (hardSphereBlockCoordinateEquiv P.card
      (hardSphereForkPackingComplementCard hT hP)).symm
        (hardSphereForkPackingRawBlockMap hT hP r) i =
      hardSphereTreeDifferencePositionMap hT r
        (hardSphereForkPackingIndexEquiv hT hP i) := by sorry
