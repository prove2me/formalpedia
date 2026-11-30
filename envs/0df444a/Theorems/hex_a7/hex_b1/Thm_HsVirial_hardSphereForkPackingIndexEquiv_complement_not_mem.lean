-- Prove2me | Theorems.hex_a7.hex_b1.Thm_HsVirial_hardSphereForkPackingIndexEquiv_complement_not_mem
-- name    : HsVirial.hardSphereForkPackingIndexEquiv_complement_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:53:13.417123+00:00
-- url     : https://prove2.me/theorems/a7b10169-bc51-51a2-94e6-6008fa05c1f5
-- title:
--   Hs Virial: hard Sphere Fork Packing Index Equiv complement not mem
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Index Equiv complement not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L411-L426
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L411-L426

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingIndexEquiv_complement_not_mem {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (i : Fin (hardSphereForkPackingComplementCard hT hP)) :
    hardSphereForkPackingIndexEquiv hT hP
        (Fin.natAdd (P.card * 2) i) ∉
      hardSphereForkPackingSelectedIndices hT hP := by sorry
