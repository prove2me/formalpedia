-- Prove2me | Theorems.hex_70.hex_e5.Thm_DirichletTransform_integral_dirichletMeasure_complex
-- name    : DirichletTransform.integral_dirichletMeasure_complex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:04:14.335101+00:00
-- url     : https://prove2.me/theorems/70e531bb-37cc-4f34-b114-7cfc82a6b0a1
-- title:
--   Dirichlet Transform: integral dirichlet Measure complex
-- statement:
--   A complex-valued integral against a real Dirichlet measure can be written using its real
--   density and the standard-simplex measure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L336-L341
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L336-L341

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
open DirichletTransform
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.integral_dirichletMeasure_complex [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (f : (ι → ℝ) → ℂ) :
    ∫ u, f u ∂dirichletMeasure b =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, (dirichletPdfReal b u : ℂ) * f u
        ∂stdSimplexMeasure := by sorry
