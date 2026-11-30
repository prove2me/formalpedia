-- Prove2me | Theorems.hex_b7.hex_72.Thm_DirichletTransform_integrableOn_regDirichletDensity_mul_carlsonTKernel
-- name    : DirichletTransform.integrableOn_regDirichletDensity_mul_carlsonTKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:31:21.414639+00:00
-- url     : https://prove2.me/theorems/b772288e-7967-50cd-b041-28c6ef9b38a2
-- title:
--   Dirichlet Transform: integrable On reg Dirichlet Density mul carlson TKernel
-- statement:
--   The native T-integrand is integrable under Carlson's parameter and variable hypotheses.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L105-L112
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L105-L112

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.integrableOn_regDirichletDensity_mul_carlsonTKernel
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonTVariableDomain) :
    IntegrableOn (fun u : ι → ℝ =>
      regDirichletDensity b u * carlsonTKernel (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) MeasureTheory.Measure.stdSimplexMeasure := by sorry
