-- Prove2me | Theorems.hex_94.hex_0f.Thm_DirichletTransform_carlsonEulerPoissonOperator_carlsonRSlit
-- name    : DirichletTransform.carlsonEulerPoissonOperator_carlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:50:30.07613+00:00
-- url     : https://prove2.me/theorems/940fb0b9-a4f1-593d-a442-42df621bd659
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator carlson RSlit
-- statement:
--   The ordinary normalization obeys the same Euler–Poisson system. At Gamma
--   poles this is an identity of totalized expressions, not a finite ordinary value.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerPoisson.lean#L33-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerPoisson.lean#L33-L39

module
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Definitions.hex_09.hex_4c.Def_Carlson_R_EulerPoisson
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonEulerPoissonOperator_carlsonRSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (carlsonRSlit t b) = 0 := by sorry
