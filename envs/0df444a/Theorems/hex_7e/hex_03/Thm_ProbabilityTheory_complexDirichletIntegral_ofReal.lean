-- Prove2me | Theorems.hex_7e.hex_03.Thm_ProbabilityTheory_complexDirichletIntegral_ofReal
-- name    : ProbabilityTheory.complexDirichletIntegral_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:55.564097+00:00
-- url     : https://prove2.me/theorems/7e0337b3-8883-50f3-bf75-786d368782d9
-- title:
--   Probability Theory: complex Dirichlet Integral of Real
-- statement:
--   The normalized native complex Dirichlet integral is a probability expectation at
--   positive real parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L92-L99
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L92-L99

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

theorem ProbabilityTheory.complexDirichletIntegral_ofReal [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (f : (ι → ℝ) → ℂ) :
    complexDirichletIntegral (fun i ↦ (b i : ℂ)) f = ∫ u, f u ∂dirichletMeasure b := by sorry
