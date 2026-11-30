-- Prove2me | Theorems.hex_65.hex_62.Thm_HsVirial_measurePreserving_hardSphereTreeFlatDifferenceMap
-- name    : HsVirial.measurePreserving_hardSphereTreeFlatDifferenceMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:59.071791+00:00
-- url     : https://prove2.me/theorems/65622694-1712-5188-bf3a-177046a97872
-- title:
--   Hs Virial: measure Preserving hard Sphere Tree Flat Difference Map
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Tree Flat Difference Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L998-L1011
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L998-L1011

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurePreserving_hardSphereTreeFlatDifferenceMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    MeasurePreserving (hardSphereTreeFlatDifferenceMap hT)
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ)) := by sorry
