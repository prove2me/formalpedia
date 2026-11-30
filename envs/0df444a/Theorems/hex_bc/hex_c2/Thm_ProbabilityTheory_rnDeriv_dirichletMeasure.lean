-- Prove2me | Theorems.hex_bc.hex_c2.Thm_ProbabilityTheory_rnDeriv_dirichletMeasure
-- name    : ProbabilityTheory.rnDeriv_dirichletMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:20:05.476052+00:00
-- url     : https://prove2.me/theorems/bcc2b784-8a3d-566d-9f38-d906d301a82b
-- title:
--   Probability Theory: rn Deriv dirichlet Measure
-- statement:
--   The Radon-Nikodym derivative of the Dirichlet measure is almost everywhere
--   equal to the Dirichlet PDF.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L87-L91
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L87-L91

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

theorem ProbabilityTheory.rnDeriv_dirichletMeasure {b : ι → ℝ} (_ : b ∈ mvRealBetaDomain) :
    (dirichletMeasure b).rnDeriv stdSimplexMeasure =ᵐ[stdSimplexMeasure]
      dirichletPdf b := by sorry
