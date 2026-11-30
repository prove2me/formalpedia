-- Prove2me | Theorems.hex_78.hex_07.Thm_HsVirial_hardSphereParentDifferenceLinearMap_det
-- name    : HsVirial.hardSphereParentDifferenceLinearMap_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:01.456775+00:00
-- url     : https://prove2.me/theorems/780757dd-0d52-5981-be49-0b17abc5897c
-- title:
--   Hs Virial: hard Sphere Parent Difference Linear Map det
-- statement:
--   The Hs Virial construction uses the hard Sphere Parent Difference Linear Map det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L76-L86
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L76-L86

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

theorem HsVirial.hardSphereParentDifferenceLinearMap_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (ord : LinearOrder ι)
    (hlt : ∀ i p, parent i = some p → @LT.lt ι ord.toLT p i) :
    LinearMap.det (hardSphereParentDifferenceLinearMap parent) = 1 := by sorry
