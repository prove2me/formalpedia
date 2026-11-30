-- Prove2me | Theorems.hex_6d.hex_dd.Thm_HsVirial_hardSphereForkPackingSignedBlockMap_fst_apply
-- name    : HsVirial.hardSphereForkPackingSignedBlockMap_fst_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:39.907256+00:00
-- url     : https://prove2.me/theorems/6ddd0bef-8caa-5720-b3db-7f541be76026
-- title:
--   Hs Virial: hard Sphere Fork Packing Signed Block Map fst apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Signed Block Map fst apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L593-L616
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L593-L616

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingSignedBlockMap_fst_apply {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (z : (Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3))
    (i : Fin P.card) :
    ((hardSphereForkPackingSignedBlockMap hT hP z).1 i).1 =
      hardSphereApplyReversal
        (hardSphereForkPackingFlatReversed hT hP
          (Fin.castAdd (hardSphereForkPackingComplementCard hT hP)
            (@finProdFinEquiv P.card 2 (i, 0))))
        ((hardSphereBlockCoordinateEquiv P.card
          (hardSphereForkPackingComplementCard hT hP)).symm z
          (Fin.castAdd (hardSphereForkPackingComplementCard hT hP)
            (@finProdFinEquiv P.card 2 (i, 0)))) := by sorry
