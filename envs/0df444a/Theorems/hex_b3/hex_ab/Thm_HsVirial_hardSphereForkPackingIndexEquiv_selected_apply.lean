-- Prove2me | Theorems.hex_b3.hex_ab.Thm_HsVirial_hardSphereForkPackingIndexEquiv_selected_apply
-- name    : HsVirial.hardSphereForkPackingIndexEquiv_selected_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:53:11.817373+00:00
-- url     : https://prove2.me/theorems/b3abafd6-584b-54f3-b783-22d6c252cc6b
-- title:
--   Hs Virial: hard Sphere Fork Packing Index Equiv selected apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Index Equiv selected apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L398-L409
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L398-L409

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingIndexEquiv_selected_apply {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (i : Fin (P.card * 2)) :
    hardSphereForkPackingIndexEquiv hT hP
        (Fin.castAdd (hardSphereForkPackingComplementCard hT hP) i) =
      hardSphereForkPackingFlatMemberIndex hT hP i := by sorry
