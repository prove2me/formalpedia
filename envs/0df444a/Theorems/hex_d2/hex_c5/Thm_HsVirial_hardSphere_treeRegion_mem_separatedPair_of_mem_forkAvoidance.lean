-- Prove2me | Theorems.hex_d2.hex_c5.Thm_HsVirial_hardSphere_treeRegion_mem_separatedPair_of_mem_forkAvoidance
-- name    : HsVirial.hardSphere_treeRegion_mem_separatedPair_of_mem_forkAvoidance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:30.69176+00:00
-- url     : https://prove2.me/theorems/d2c566a1-d1ed-546d-95c9-b0e4c630ace5
-- title:
--   Hs Virial: hard Sphere tree Region mem separated Pair of mem fork Avoidance
-- statement:
--   The Hs Virial construction uses the hard Sphere tree Region mem separated Pair of mem fork Avoidance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L153-L167
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L153-L167

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_treeRegion_mem_separatedPair_of_mem_forkAvoidance
    {k : Nat} [NeZero k] {r : HardSphereConfiguration k 3}
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P)
    (hr : r ∈ hardSphereTreeRegion T)
    (hrAvoid : r ∈ hardSphereForkAvoidanceRegion T P)
    {f : HardSphereForkTriple k} (hf : f ∈ P) :
    hardSphereForkRelativePair r f.1 f.2.1 f.2.2 ∈
      hardSphereSeparatedPairRegion := by sorry
