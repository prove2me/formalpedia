-- Prove2me | Theorems.hex_b3.hex_4b.Thm_HsVirial_measurePreserving_hardSphereTreeDifferencePositionMap
-- name    : HsVirial.measurePreserving_hardSphereTreeDifferencePositionMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:11.388127+00:00
-- url     : https://prove2.me/theorems/b34b1309-74eb-58e8-8c49-a4a650d67810
-- title:
--   Hs Virial: measure Preserving hard Sphere Tree Difference Position Map
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Tree Difference Position Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1035-L1056
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L1035-L1056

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

theorem HsVirial.measurePreserving_hardSphereTreeDifferencePositionMap {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    MeasurePreserving (hardSphereTreeDifferencePositionMap hT)
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure (Fin (k - 1) → HSPosition 3)) := by sorry
