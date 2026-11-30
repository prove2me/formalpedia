-- Prove2me | Theorems.hex_99.hex_c0.Thm_ProbabilityTheory_regDirichletIntegral_smul
-- name    : ProbabilityTheory.regDirichletIntegral_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:31:08.648068+00:00
-- url     : https://prove2.me/theorems/99c017f8-ac7e-5073-9b5f-5f0c4c56ae2a
-- title:
--   Probability Theory: reg Dirichlet Integral smul
-- statement:
--   `regDirichletIntegral` commutes with complex scalar multiplication.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L211-L218
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L211-L218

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

theorem ProbabilityTheory.regDirichletIntegral_smul (b : ι → ℂ) (f : (ι → ℝ) → ℂ) (c : ℂ)
    : regDirichletIntegral b (fun u => c * f u) =
    c * regDirichletIntegral b f := by sorry
