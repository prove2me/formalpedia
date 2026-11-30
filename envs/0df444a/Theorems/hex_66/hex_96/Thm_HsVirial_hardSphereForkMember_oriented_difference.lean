-- Prove2me | Theorems.hex_66.hex_96.Thm_HsVirial_hardSphereForkMember_oriented_difference
-- name    : HsVirial.hardSphereForkMember_oriented_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:49:54.083485+00:00
-- url     : https://prove2.me/theorems/669649d0-7ea4-5483-9f86-56d34058b28f
-- title:
--   Hs Virial: hard Sphere Fork Member oriented difference
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Member oriented difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L126-L163
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L126-L163

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkMember_oriented_difference {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    {hT : T ∈ treeUniverse (V := Fin k)}
    (hP : hardSphereForkPacking T P)
    {f : HardSphereForkTriple k} (hf : f ∈ P) (j : Fin 2)
    (he : hardSphereForkMemberEdge f j ∈ T)
    (r : HardSphereConfiguration k 3) :
    (if hardSphereForkMemberReversed hT f j he then
        -hardSphereTreeDifference hT r
          (hardSphereForkMemberIndex hT f j he)
      else
        hardSphereTreeDifference hT r
          (hardSphereForkMemberIndex hT f j he)) =
      hardSpherePosition r (hardSphereForkMemberVertex f j) -
        hardSpherePosition r f.1 := by sorry
