-- Prove2me | Theorems.hex_8d.hex_88.Thm_ProbabilityTheory_integral_dirichletMeasure
-- name    : ProbabilityTheory.integral_dirichletMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:08.949647+00:00
-- url     : https://prove2.me/theorems/8d885650-26df-5dcc-a4b2-b2639136cca6
-- title:
--   Probability Theory: integral dirichlet Measure
-- statement:
--   Real-valued integration against the Dirichlet probability measure is integration
--   against its density on the simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L136-L142
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L136-L142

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

theorem ProbabilityTheory.integral_dirichletMeasure [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain)
    (f : (ι → ℝ) → ℝ) :
    ∫ u, f u ∂(dirichletMeasure b) =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι,
        f u * dirichletPdfReal b u ∂stdSimplexMeasure := by sorry
