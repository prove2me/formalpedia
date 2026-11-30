-- Prove2me | Theorems.hex_7c.hex_dd.Thm_HsVirial_measurePreserving_hardSphereForkPackingFlatSignMap
-- name    : HsVirial.measurePreserving_hardSphereForkPackingFlatSignMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:58.571332+00:00
-- url     : https://prove2.me/theorems/7cddc8df-2365-4cc8-80cd-b084d8fb8cee
-- title:
--   Hs Virial: measure Preserving hard Sphere Fork Packing Flat Sign Map
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Fork Packing Flat Sign Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L540-L556
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L540-L556

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurePreserving_hardSphereForkPackingFlatSignMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    MeasurePreserving (hardSphereForkPackingFlatSignMap hT hP)
      (volume : Measure (Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP) →
        HSPosition 3))
      (volume : Measure (Fin (P.card * 2 + hardSphereForkPackingComplementCard hT hP) →
        HSPosition 3)) := by sorry
