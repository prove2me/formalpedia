-- Prove2me | Theorems.hex_d9.hex_da.Thm_HsVirial_hardSphere_nbc_region_measure_le_forkAvoidance
-- name    : HsVirial.hardSphere_nbc_region_measure_le_forkAvoidance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:11.487144+00:00
-- url     : https://prove2.me/theorems/d9daa8fe-1ea6-5979-8a27-5cc7242a7ead
-- title:
--   Hs Virial: hard Sphere nbc region measure le fork Avoidance
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region measure le fork Avoidance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L111-L120
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L111-L120

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_nbc_region_measure_le_forkAvoidance
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    (volume : Measure (HardSphereConfiguration k 3))
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      volume (hardSphereForkAvoidanceRegion T P) := by sorry
