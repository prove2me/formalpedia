-- Prove2me | Theorems.hex_54.hex_7c.Thm_HsVirial_hardSphereForkPackingBlockMap_snd_member_apply
-- name    : HsVirial.hardSphereForkPackingBlockMap_snd_member_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:51:47.092154+00:00
-- url     : https://prove2.me/theorems/547c29ea-dbef-52e7-9cb1-be7551a2746f
-- title:
--   Hs Virial: hard Sphere Fork Packing Block Map snd member apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Block Map snd member apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L697-L715
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L697-L715

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingBlockMap_snd_member_apply {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (r : HardSphereConfiguration k 3) (i : Fin P.card) :
    ((hardSphereForkPackingBlockMap hT hP r).1 i).2 =
      hardSpherePosition r
          (hardSphereForkMemberVertex (P.equivFin.symm i).val 1) -
        hardSpherePosition r (P.equivFin.symm i).val.1 := by sorry
