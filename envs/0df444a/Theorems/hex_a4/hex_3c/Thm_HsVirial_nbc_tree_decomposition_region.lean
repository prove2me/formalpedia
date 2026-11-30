-- Prove2me | Theorems.hex_a4.hex_3c.Thm_HsVirial_nbc_tree_decomposition_region
-- name    : HsVirial.nbc_tree_decomposition_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:14.140234+00:00
-- url     : https://prove2.me/theorems/a43c6d38-cf7a-5935-824c-1337b703667f
-- title:
--   Hs Virial: nbc tree decomposition region
-- statement:
--   The Hs Virial construction uses the nbc tree decomposition region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L536-L555
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L536-L555

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
open Classical

theorem HsVirial.nbc_tree_decomposition_region {X : Type*}
    (active : X → Sym2 V → Bool) (x : X) :
    (if (overlapGraph (active x)).Connected then
        NBC (overlapGraph (active x)) else 0) =
      ∑ T ∈ treeUniverse, if x ∈ nbcRegion active T then 1 else 0 := by sorry
