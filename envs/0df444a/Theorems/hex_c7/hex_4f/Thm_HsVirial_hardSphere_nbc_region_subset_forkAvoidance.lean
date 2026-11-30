-- Prove2me | Theorems.hex_c7.hex_4f.Thm_HsVirial_hardSphere_nbc_region_subset_forkAvoidance
-- name    : HsVirial.hardSphere_nbc_region_subset_forkAvoidance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:08.208386+00:00
-- url     : https://prove2.me/theorems/c74f4d47-d20b-5273-b2b1-eb934dc503d9
-- title:
--   Hs Virial: hard Sphere nbc region subset fork Avoidance
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region subset fork Avoidance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L96-L109
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L96-L109

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_nbc_region_subset_forkAvoidance
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T ⊆
      hardSphereForkAvoidanceRegion T P := by sorry
