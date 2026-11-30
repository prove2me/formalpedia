-- Prove2me | Theorems.hex_70.hex_cd.Thm_HsVirial_mem_treeUniverse_of_mem_graphNBCTreeSubsets
-- name    : HsVirial.mem_treeUniverse_of_mem_graphNBCTreeSubsets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:40.863352+00:00
-- url     : https://prove2.me/theorems/70cdf840-8326-5033-9cab-f0e155259a1b
-- title:
--   Hs Virial: mem tree Universe of mem graph NBCTree Subsets
-- statement:
--   The Hs Virial construction uses the mem tree Universe of mem graph NBCTree Subsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L485-L489
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L485-L489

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

theorem HsVirial.mem_treeUniverse_of_mem_graphNBCTreeSubsets
    {x : Sym2 V → Bool} {T : Finset (Sym2 V)}
    (hT : T ∈ graphNBCTreeSubsets (overlapGraph x)) :
    T ∈ treeUniverse := by sorry
