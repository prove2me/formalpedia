-- Prove2me | Theorems.hex_d8.hex_1b.Thm_DirichletTransform_TwoVariable_integrableOn_regDirichletDensity_mul_TKernel
-- name    : DirichletTransform.TwoVariable.integrableOn_regDirichletDensity_mul_TKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:06.320816+00:00
-- url     : https://prove2.me/theorems/d81b85db-f4a7-5e97-986b-4b83cf92d8e3
-- title:
--   Two Variable: integrable On reg Dirichlet Density mul TKernel
-- statement:
--   The two-variable T-integrand is integrable on its native parameter and variable domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L43-L50
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L43-L50

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.integrableOn_regDirichletDensity_mul_TKernel
    {b₀ b₁ x y : ℂ} (hb : pair b₀ b₁ ∈ mvBetaConvergent)
    (hxy : TVariableDomain x y) :
    IntegrableOn (fun u : Fin 2 → ℝ =>
      regDirichletDensity (pair b₀ b₁) u *
        carlsonTKernel (carlsonAffineForm (pair x y) u))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) MeasureTheory.Measure.stdSimplexMeasure := by sorry
