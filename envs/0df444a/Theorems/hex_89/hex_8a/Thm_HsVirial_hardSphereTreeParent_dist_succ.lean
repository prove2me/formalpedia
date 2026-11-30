-- Prove2me | Theorems.hex_89.hex_8a.Thm_HsVirial_hardSphereTreeParent_dist_succ
-- name    : HsVirial.hardSphereTreeParent_dist_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:11.797239+00:00
-- url     : https://prove2.me/theorems/898adf21-73ae-55fb-80b8-9cc83f44c452
-- title:
--   Hs Virial: hard Sphere Tree Parent dist succ
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent dist succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L86-L92
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L86-L92

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereTreeParent_dist_succ {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) :
    (hardSphereTreeGraph T).dist 0 (hardSphereTreeParent hT i) + 1 =
      (hardSphereTreeGraph T).dist 0 (hardSphereFreeParticleIndex i) := by sorry
