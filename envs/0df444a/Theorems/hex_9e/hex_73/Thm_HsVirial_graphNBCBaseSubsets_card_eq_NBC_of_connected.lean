-- Prove2me | Theorems.hex_9e.hex_73.Thm_HsVirial_graphNBCBaseSubsets_card_eq_NBC_of_connected
-- name    : HsVirial.graphNBCBaseSubsets_card_eq_NBC_of_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:16.990651+00:00
-- url     : https://prove2.me/theorems/9e73c9f0-8689-5577-8e1f-4b244d233a1e
-- title:
--   Hs Virial: graph NBCBase Subsets card eq NBC of connected
-- statement:
--   The Hs Virial construction uses the graph NBCBase Subsets card eq NBC of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L412-L416
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L412-L416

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

theorem HsVirial.graphNBCBaseSubsets_card_eq_NBC_of_connected
    {G : SimpleGraph V} (hG : G.Connected) :
    (graphNBCBaseSubsets G).card = NBC G := by sorry
