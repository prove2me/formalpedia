-- Prove2me | Theorems.hex_b6.hex_28.Thm_HsVirial_measurePreserving_hardSphereParentDifferenceLinearMap
-- name    : HsVirial.measurePreserving_hardSphereParentDifferenceLinearMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:19.136683+00:00
-- url     : https://prove2.me/theorems/b62814a8-ca1c-543c-b986-a5a645b93533
-- title:
--   Hs Virial: measure Preserving hard Sphere Parent Difference Linear Map
-- statement:
--   The Hs Virial construction uses the measure Preserving hard Sphere Parent Difference Linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L88-L101
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L88-L101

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

theorem HsVirial.measurePreserving_hardSphereParentDifferenceLinearMap
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (ord : LinearOrder ι)
    (hlt : ∀ i p, parent i = some p → @LT.lt ι ord.toLT p i) :
    MeasurePreserving (hardSphereParentDifferenceLinearMap parent)
      (volume : Measure (ι → ℝ)) (volume : Measure (ι → ℝ)) := by sorry
