-- Prove2me | Theorems.hex_c5.hex_08.Thm_HsVirial_mem_graphNBCTreeSubsets_iff_mem_treeUniverse_and_region
-- name    : HsVirial.mem_graphNBCTreeSubsets_iff_mem_treeUniverse_and_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:41.920135+00:00
-- url     : https://prove2.me/theorems/c508f065-acb8-56aa-8e34-c24563663d95
-- title:
--   Hs Virial: mem graph NBCTree Subsets iff mem tree Universe and region
-- statement:
--   The Hs Virial construction uses the mem graph NBCTree Subsets iff mem tree Universe and region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L491-L508
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L491-L508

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

theorem HsVirial.mem_graphNBCTreeSubsets_iff_mem_treeUniverse_and_region
    {X : Type*} (active : X → Sym2 V → Bool) (x : X)
    {T : Finset (Sym2 V)} (_hT : T ∈ treeUniverse) :
    T ∈ graphNBCTreeSubsets (overlapGraph (active x)) ↔
      x ∈ nbcRegion active T := by sorry
