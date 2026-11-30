-- Prove2me | Theorems.hex_ae.hex_66.Thm_HsVirial_hardSphere_nbc_region_disjoint_forkEvent
-- name    : HsVirial.hardSphere_nbc_region_disjoint_forkEvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:20.34713+00:00
-- url     : https://prove2.me/theorems/ae66d2be-f7a0-5c5b-a2e8-7833eb658a4a
-- title:
--   Hs Virial: hard Sphere nbc region disjoint fork Event
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region disjoint fork Event property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L247-L257
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L247-L257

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

theorem HsVirial.hardSphere_nbc_region_disjoint_forkEvent
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k}
    (hf : hardSphereFork T a b c) :
    Disjoint
      (nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T)
      (hardSphereForkEvent T a b c) := by sorry
