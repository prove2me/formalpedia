-- Prove2me | Theorems.hex_8c.hex_96.Thm_ProbabilityTheory_complexDirichletIntegral_ofReal_ofReal
-- name    : ProbabilityTheory.complexDirichletIntegral_ofReal_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:04:38.225064+00:00
-- url     : https://prove2.me/theorems/8c96ba34-2bbf-5dfd-bf45-85b923310572
-- title:
--   Probability Theory: complex Dirichlet Integral of Real of Real
-- statement:
--   Real-valued probability expectations can be recovered by specializing the complex
--   Dirichlet integral in both its parameters and its integrand.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L117-L121
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L117-L121

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.complexDirichletIntegral_ofReal_ofReal [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (f : (ι → ℝ) → ℝ) :
    complexDirichletIntegral (fun i ↦ (b i : ℂ)) (fun u ↦ (f u : ℂ)) =
      ((∫ u, f u ∂dirichletMeasure b) : ℂ) := by sorry
