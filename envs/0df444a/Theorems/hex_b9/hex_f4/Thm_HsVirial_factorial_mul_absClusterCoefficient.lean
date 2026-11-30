-- Prove2me | Theorems.hex_b9.hex_f4.Thm_HsVirial_factorial_mul_absClusterCoefficient
-- name    : HsVirial.factorial_mul_absClusterCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:26.460365+00:00
-- url     : https://prove2.me/theorems/b9f4e057-d0fb-5e5d-ac12-92b8221b9668
-- title:
--   Hs Virial: factorial mul abs Cluster Coefficient
-- statement:
--   The Hs Virial construction uses the factorial mul abs Cluster Coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L657-L670
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L657-L670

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

theorem HsVirial.factorial_mul_absClusterCoefficient
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (active : X → Sym2 V → Bool)
    (hmeas : ∀ T ∈ treeUniverse, MeasurableSet (nbcRegion active T)) :
      ((Fintype.card V).factorial : ℝ≥0∞) *
        absClusterCoefficient μ active =
      ∑ T ∈ treeUniverse, μ (nbcRegion active T) := by sorry
