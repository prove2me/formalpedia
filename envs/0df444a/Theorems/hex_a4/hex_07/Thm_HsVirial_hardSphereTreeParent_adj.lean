-- Prove2me | Theorems.hex_a4.hex_07.Thm_HsVirial_hardSphereTreeParent_adj
-- name    : HsVirial.hardSphereTreeParent_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:21.789061+00:00
-- url     : https://prove2.me/theorems/a4079413-2fb2-5abc-b765-13f0b18cea9b
-- title:
--   Hs Virial: hard Sphere Tree Parent adj
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L78-L84
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L78-L84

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

theorem HsVirial.hardSphereTreeParent_adj {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) :
    (hardSphereTreeGraph T).Adj (hardSphereTreeParent hT i)
      (hardSphereFreeParticleIndex i) := by sorry
