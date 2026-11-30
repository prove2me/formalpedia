-- Prove2me | Theorems.hex_6e.hex_9a.Thm_HsVirial_measurable_nbcRegion_indicator
-- name    : HsVirial.measurable_nbcRegion_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:20.162724+00:00
-- url     : https://prove2.me/theorems/6e9ab57d-0862-50da-b78b-e9b85944287d
-- title:
--   Hs Virial: measurable nbc Region indicator
-- statement:
--   The Hs Virial construction uses the measurable nbc Region indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L610-L615
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L610-L615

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

theorem HsVirial.measurable_nbcRegion_indicator {X : Type*}
    [MeasurableSpace X]
    (active : X → Sym2 V → Bool) {T : Finset (Sym2 V)}
    (_hT : T ∈ treeUniverse) (hmeas : MeasurableSet (nbcRegion active T)) :
    Measurable ((nbcRegion active T).indicator (fun _ : X => (1 : ℝ≥0∞))) := by sorry
