-- Prove2me | Theorems.hex_82.hex_d9.Thm_HsVirial_graphEdgeFinset_overlapGraph
-- name    : HsVirial.graphEdgeFinset_overlapGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:26.225751+00:00
-- url     : https://prove2.me/theorems/82d9556d-05db-5a72-9288-74c9704c0f3c
-- title:
--   Hs Virial: graph Edge Finset overlap Graph
-- statement:
--   The Hs Virial construction uses the graph Edge Finset overlap Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L56-L61
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L56-L61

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
omit [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.graphEdgeFinset_overlapGraph (x : Sym2 V → Bool) :
    graphEdgeFinset (overlapGraph x) = activeEdgeFinset x := by sorry
