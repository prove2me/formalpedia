-- Prove2me | Theorems.hex_c0.hex_5b.Thm_HsVirial_hardSphereParentDifferenceLinearMap_toMatrix_diag
-- name    : HsVirial.hardSphereParentDifferenceLinearMap_toMatrix_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:47.407386+00:00
-- url     : https://prove2.me/theorems/c05bc25e-5b49-554a-a1b8-a0ca479c660e
-- title:
--   Hs Virial: hard Sphere Parent Difference Linear Map to Matrix diag
-- statement:
--   The Hs Virial construction uses the hard Sphere Parent Difference Linear Map to Matrix diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L62-L74
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L62-L74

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

theorem HsVirial.hardSphereParentDifferenceLinearMap_toMatrix_diag
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (ord : LinearOrder ι)
    (hlt : ∀ i p, parent i = some p → @LT.lt ι ord.toLT p i) (i : ι) :
    LinearMap.toMatrix'
      (hardSphereParentDifferenceLinearMap parent) i i = 1 := by sorry
