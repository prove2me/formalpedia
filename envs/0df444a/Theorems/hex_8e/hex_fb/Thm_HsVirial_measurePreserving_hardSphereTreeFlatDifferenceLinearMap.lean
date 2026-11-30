-- Prove2me | Theorems.hex_8e.hex_fb.Thm_HsVirial_measurePreserving_hardSphereTreeFlatDifferenceLinearMap
-- name    : HsVirial.measurePreserving_hardSphereTreeFlatDifferenceLinearMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:05.961505+00:00
-- url     : https://prove2.me/theorems/8efb7439-3aa6-5390-9af4-a8621f658547
-- title:
--   Hs Virial: measure Preserving hard Sphere Tree Flat Difference Linear Map
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Tree Flat Difference Linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L183-L197
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L183-L197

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

theorem HsVirial.measurePreserving_hardSphereTreeFlatDifferenceLinearMap
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    MeasurePreserving (hardSphereTreeFlatDifferenceLinearMap hT)
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ))
      (volume : Measure (Fin (k - 1) × Fin 3 → ℝ)) := by sorry
