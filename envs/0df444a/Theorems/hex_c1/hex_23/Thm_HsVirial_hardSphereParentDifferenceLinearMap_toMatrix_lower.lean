-- Prove2me | Theorems.hex_c1.hex_23.Thm_HsVirial_hardSphereParentDifferenceLinearMap_toMatrix_lower
-- name    : HsVirial.hardSphereParentDifferenceLinearMap_toMatrix_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:30.495305+00:00
-- url     : https://prove2.me/theorems/c12340b1-88f5-49f3-b136-d8fc3f7c1c10
-- title:
--   Hs Virial: hard Sphere Parent Difference Linear Map to Matrix lower
-- statement:
--   The Hs Virial construction uses the hard Sphere Parent Difference Linear Map to Matrix lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L43-L60
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L43-L60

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

theorem HsVirial.hardSphereParentDifferenceLinearMap_toMatrix_lower
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (ord : LinearOrder ι)
    (hlt : ∀ i p, parent i = some p → @LT.lt ι ord.toLT p i) :
    (LinearMap.toMatrix'
      (hardSphereParentDifferenceLinearMap parent)).BlockTriangular
        (⇑OrderDual.toDual) := by sorry
