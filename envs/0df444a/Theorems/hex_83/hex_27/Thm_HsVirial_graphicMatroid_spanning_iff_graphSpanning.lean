-- Prove2me | Theorems.hex_83.hex_27.Thm_HsVirial_graphicMatroid_spanning_iff_graphSpanning
-- name    : HsVirial.graphicMatroid_spanning_iff_graphSpanning
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:03.831897+00:00
-- url     : https://prove2.me/theorems/8327e763-d3ea-5afd-aabd-c9d45a78c49b
-- title:
--   Hs Virial: graphic Matroid spanning iff graph Spanning
-- statement:
--   The Hs Virial construction uses the graphic Matroid spanning iff graph Spanning property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L205-L293
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L205-L293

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
omit [LinearOrder (Sym2 V)]

theorem HsVirial.graphicMatroid_spanning_iff_graphSpanning
    {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : A ⊆ graphEdgeFinset G) :
    (graphicMatroid G).Spanning (A : Set (Sym2 V)) ↔
      IsGraphSpanning G A := by sorry
