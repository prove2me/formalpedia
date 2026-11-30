-- Prove2me | Theorems.hex_7c.hex_68.Thm_HsVirial_hardSphereParentDifferenceLinearMap_apply
-- name    : HsVirial.hardSphereParentDifferenceLinearMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:17.67513+00:00
-- url     : https://prove2.me/theorems/7c68f652-3d67-51f7-9a46-a145cb8a9137
-- title:
--   Hs Virial: hard Sphere Parent Difference Linear Map apply
-- statement:
--   The Hs Virial construction uses the hard Sphere Parent Difference Linear Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L35-L41
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L35-L41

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

theorem HsVirial.hardSphereParentDifferenceLinearMap_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (x : ι → ℝ) (i : ι) :
    hardSphereParentDifferenceLinearMap parent x i = match parent i with
      | none => x i
      | some p => x i - x p := by sorry
