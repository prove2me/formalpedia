-- Prove2me | Theorems.hex_be.hex_71.Thm_HsVirial_hardSphereTreeParent_mem
-- name    : HsVirial.hardSphereTreeParent_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:22.17319+00:00
-- url     : https://prove2.me/theorems/be718873-3a88-5f5e-9c24-c33fafa9b840
-- title:
--   Hs Virial: hard Sphere Tree Parent mem
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L94-L101
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L94-L101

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

theorem HsVirial.hardSphereTreeParent_mem {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) :
    s(hardSphereTreeParent hT i, hardSphereFreeParticleIndex i) ∈ T := by sorry
