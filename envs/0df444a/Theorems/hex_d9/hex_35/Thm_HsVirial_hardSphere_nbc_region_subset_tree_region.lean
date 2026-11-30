-- Prove2me | Theorems.hex_d9.hex_35.Thm_HsVirial_hardSphere_nbc_region_subset_tree_region
-- name    : HsVirial.hardSphere_nbc_region_subset_tree_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:12.167839+00:00
-- url     : https://prove2.me/theorems/d9351e64-c698-5ae9-9c08-1017009b1501
-- title:
--   Hs Virial: hard Sphere nbc region subset tree region
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region subset tree region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L225-L238
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L225-L238

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_nbc_region_subset_tree_region
    {k : Nat} [NeZero k]
    {r : HardSphereConfiguration k 3}
    {T : Finset (Sym2 (Fin k))}
    (hr : r ∈ nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := 3)) T) :
    r ∈ hardSphereTreeRegion T := by sorry
