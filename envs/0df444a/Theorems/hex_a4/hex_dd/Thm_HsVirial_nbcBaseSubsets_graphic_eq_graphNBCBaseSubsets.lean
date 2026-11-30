-- Prove2me | Theorems.hex_a4.hex_dd.Thm_HsVirial_nbcBaseSubsets_graphic_eq_graphNBCBaseSubsets
-- name    : HsVirial.nbcBaseSubsets_graphic_eq_graphNBCBaseSubsets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:39.837025+00:00
-- url     : https://prove2.me/theorems/a4ddad40-f746-55c7-b109-ba1d43487613
-- title:
--   Hs Virial: nbc Base Subsets graphic eq graph NBCBase Subsets
-- statement:
--   The Hs Virial construction uses the nbc Base Subsets graphic eq graph NBCBase Subsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L336-L385
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L336-L385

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

theorem HsVirial.nbcBaseSubsets_graphic_eq_graphNBCBaseSubsets
    (G : SimpleGraph V) :
    nbcBaseSubsets (graphicMatroid G) = graphNBCBaseSubsets G := by sorry
