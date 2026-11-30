-- Prove2me | Theorems.hex_d3.hex_94.Thm_HsVirial_hardSphere_nbc_region_subset_forkPackingSeparatedRegion
-- name    : HsVirial.hardSphere_nbc_region_subset_forkPackingSeparatedRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:13.785526+00:00
-- url     : https://prove2.me/theorems/d3941968-4261-5d3b-933c-2937c9bf10cc
-- title:
--   Hs Virial: hard Sphere nbc region subset fork Packing Separated Region
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region subset fork Packing Separated Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L194-L205
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L194-L205

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_nbc_region_subset_forkPackingSeparatedRegion
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T ⊆
      hardSphereForkPackingSeparatedRegion P := by sorry
