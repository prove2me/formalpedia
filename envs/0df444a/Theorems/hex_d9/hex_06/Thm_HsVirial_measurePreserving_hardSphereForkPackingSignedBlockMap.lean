-- Prove2me | Theorems.hex_d9.hex_06.Thm_HsVirial_measurePreserving_hardSphereForkPackingSignedBlockMap
-- name    : HsVirial.measurePreserving_hardSphereForkPackingSignedBlockMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:40.966138+00:00
-- url     : https://prove2.me/theorems/d90695ea-0411-59f3-a8b7-474d56b02f08
-- title:
--   Hs Virial: measure Preserving hard Sphere Fork Packing Signed Block Map
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Fork Packing Signed Block Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L573-L591
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L573-L591

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurePreserving_hardSphereForkPackingSignedBlockMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    MeasurePreserving (hardSphereForkPackingSignedBlockMap hT hP)
      (volume : Measure ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3)))
      (volume : Measure ((Fin P.card → (HSPosition 3 × HSPosition 3)) ×
        (Fin (hardSphereForkPackingComplementCard hT hP) → HSPosition 3))) := by sorry
