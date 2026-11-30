-- Prove2me | Theorems.hex_58.hex_01.Thm_ProbabilityTheory_integral_dirichletMeasure_smul
-- name    : ProbabilityTheory.integral_dirichletMeasure_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:25.673621+00:00
-- url     : https://prove2.me/theorems/58017eb8-c24d-56c8-a45d-04876865123b
-- title:
--   Probability Theory: integral dirichlet Measure smul
-- statement:
--   Unwraps an integral against the Dirichlet measure into an integral against the
--   standard simplex measure, explicitly multiplying the function by the Dirichlet density.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L109-L132
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L109-L132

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

theorem ProbabilityTheory.integral_dirichletMeasure_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain)
    (f : (ι → ℝ) → E) :
    ∫ u, f u ∂(dirichletMeasure b) =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι,
        dirichletPdfReal b u • f u ∂stdSimplexMeasure := by sorry
