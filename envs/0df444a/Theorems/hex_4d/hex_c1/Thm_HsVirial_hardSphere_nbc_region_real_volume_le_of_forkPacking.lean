-- Prove2me | Theorems.hex_4d.hex_c1.Thm_HsVirial_hardSphere_nbc_region_real_volume_le_of_forkPacking
-- name    : HsVirial.hardSphere_nbc_region_real_volume_le_of_forkPacking
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:51:53.572139+00:00
-- url     : https://prove2.me/theorems/4dc1b1c8-bfd6-5ced-8283-d8a7c38582bd
-- title:
--   Hs Virial: hard Sphere nbc region real volume le of fork Packing
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region real volume le of fork Packing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L784-L801
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L784-L801

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_nbc_region_real_volume_le_of_forkPacking {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ P.card *
        hardSphereKappa ^ hardSphereForkPackingComplementCard hT hP := by sorry
