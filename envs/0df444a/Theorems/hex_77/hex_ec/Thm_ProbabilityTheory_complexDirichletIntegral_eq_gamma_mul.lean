-- Prove2me | Theorems.hex_77.hex_ec.Thm_ProbabilityTheory_complexDirichletIntegral_eq_gamma_mul
-- name    : ProbabilityTheory.complexDirichletIntegral_eq_gamma_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:59:58.345848+00:00
-- url     : https://prove2.me/theorems/77ec4db2-9fe2-5d0e-81a6-ba400a8d81a0
-- title:
--   Probability Theory: complex Dirichlet Integral eq gamma mul
-- statement:
--   Native normalization and regularization differ by the Gamma factor of the total
--   parameter. No assertion of analytic continuation is involved.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L173-L176
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L173-L176

module
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.complexDirichletIntegral_eq_gamma_mul (b : ι → ℂ) (f : (ι → ℝ) → ℂ) :
    complexDirichletIntegral b f = Gamma (∑ i, b i) * regDirichletIntegral b f := by sorry
