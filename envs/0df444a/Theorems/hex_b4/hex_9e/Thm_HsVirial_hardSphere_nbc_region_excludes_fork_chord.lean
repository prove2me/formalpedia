-- Prove2me | Theorems.hex_b4.hex_9e.Thm_HsVirial_hardSphere_nbc_region_excludes_fork_chord
-- name    : HsVirial.hardSphere_nbc_region_excludes_fork_chord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:13.545339+00:00
-- url     : https://prove2.me/theorems/b49e01fe-0692-5211-8f25-be2ce2761a80
-- title:
--   Hs Virial: hard Sphere nbc region excludes fork chord
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region excludes fork chord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L124-L172
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L124-L172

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

theorem HsVirial.hardSphere_nbc_region_excludes_fork_chord
    {k : Nat} [NeZero k] (r : HardSphereConfiguration k 3)
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k}
    (hr : r ∈ nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := 3)) T)
    (hf : hardSphereFork T a b c)
    (hbc : ‖hardSpherePosition r b - hardSpherePosition r c‖ < (1 : ℝ)) :
    False := by sorry
