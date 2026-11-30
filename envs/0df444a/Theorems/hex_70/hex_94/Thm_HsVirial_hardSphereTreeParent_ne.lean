-- Prove2me | Theorems.hex_70.hex_94.Thm_HsVirial_hardSphereTreeParent_ne
-- name    : HsVirial.hardSphereTreeParent_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:26.8475+00:00
-- url     : https://prove2.me/theorems/709431db-d4c7-5b40-a700-59dbd663a968
-- title:
--   Hs Virial: hard Sphere Tree Parent ne
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L71-L76
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L71-L76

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

theorem HsVirial.hardSphereTreeParent_ne {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) :
    hardSphereTreeParent hT i ≠ hardSphereFreeParticleIndex i := by sorry
