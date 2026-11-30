-- Prove2me | Theorems.hex_69.hex_b3.Thm_ProbabilityTheory_integral_dirichletMeasure_one
-- name    : ProbabilityTheory.integral_dirichletMeasure_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:49:57.052053+00:00
-- url     : https://prove2.me/theorems/69b33987-c34f-5f16-b3dc-ddd2ffe2a71d
-- title:
--   Probability Theory: integral dirichlet Measure one
-- statement:
--   The total mass / integral of the constant function 1 with respect to the Dirichlet
--   measure is 1.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L225-L230
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L225-L230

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

theorem ProbabilityTheory.integral_dirichletMeasure_one [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    ∫ _, (1 : ℝ) ∂(dirichletMeasure b) = 1 := by sorry
