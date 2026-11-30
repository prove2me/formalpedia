-- Prove2me | Theorems.hex_91.hex_01.Thm_HsVirial_measurableSet_hardSphereTreeDifferenceRegion
-- name    : HsVirial.measurableSet_hardSphereTreeDifferenceRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:56.262065+00:00
-- url     : https://prove2.me/theorems/91017374-cc99-5f22-8d84-d5e207b11314
-- title:
--   Hs Virial: measurable Set hard Sphere Tree Difference Region
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Tree Difference Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L197-L213
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L197-L213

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

theorem HsVirial.measurableSet_hardSphereTreeDifferenceRegion {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    MeasurableSet (hardSphereTreeDifferenceRegion hT) := by sorry
