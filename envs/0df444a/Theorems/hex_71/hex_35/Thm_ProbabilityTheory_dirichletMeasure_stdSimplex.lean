-- Prove2me | Theorems.hex_71.hex_35.Thm_ProbabilityTheory_dirichletMeasure_stdSimplex
-- name    : ProbabilityTheory.dirichletMeasure_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:13.044613+00:00
-- url     : https://prove2.me/theorems/7135baf4-346a-4e66-83ba-8a0bd528d468
-- title:
--   Probability Theory: dirichlet Measure std Simplex
-- statement:
--   The measure of the standard simplex under the Dirichlet measure equals 1.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L145-L182
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L145-L182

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

theorem ProbabilityTheory.dirichletMeasure_stdSimplex
    [Nonempty ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    dirichletMeasure b (Convexity.StdSimplex.coordinateSet ℝ ι) = 1 := by sorry
