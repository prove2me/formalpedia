-- Prove2me | Theorems.hex_88.hex_ee.Thm_HsVirial_hardSphere_forkEvent_subset_treeRegion
-- name    : HsVirial.hardSphere_forkEvent_subset_treeRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:49.607287+00:00
-- url     : https://prove2.me/theorems/88eef6c7-8c3a-4073-ad8f-b9df60fd27a9
-- title:
--   Hs Virial: hard Sphere fork Event subset tree Region
-- statement:
--   The Hs Virial construction uses the hard Sphere fork Event subset tree Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L240-L245
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L240-L245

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

theorem HsVirial.hardSphere_forkEvent_subset_treeRegion
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k} :
    hardSphereForkEvent T a b c ⊆ hardSphereTreeRegion T := by sorry
