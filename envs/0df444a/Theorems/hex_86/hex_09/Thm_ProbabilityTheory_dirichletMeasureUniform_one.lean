-- Prove2me | Theorems.hex_86.hex_09.Thm_ProbabilityTheory_dirichletMeasureUniform_one
-- name    : ProbabilityTheory.dirichletMeasureUniform_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:57:37.831055+00:00
-- url     : https://prove2.me/theorems/8609a540-73f0-5bf4-a5d3-2a1bc644b38f
-- title:
--   Probability Theory: dirichlet Measure Uniform one
-- statement:
--   The case of all `b` parameters equal to 1 reduces to scaled Lebesgue measure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L242-L278
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L242-L278

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.dirichletMeasureUniform_one :
    dirichletMeasureUniform (ι := ι) 1 =
      (1 / stdSimplexMeasure (Convexity.StdSimplex.coordinateSet ℝ ι)) •
      stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι) := by sorry
