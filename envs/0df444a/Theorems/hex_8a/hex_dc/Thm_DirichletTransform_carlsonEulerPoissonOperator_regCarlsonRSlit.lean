-- Prove2me | Theorems.hex_8a.hex_dc.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonRSlit
-- name    : DirichletTransform.carlsonEulerPoissonOperator_regCarlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:59.925439+00:00
-- url     : https://prove2.me/theorems/8adc3650-6cb0-4369-a889-8dc4589fbf80
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator reg Carlson RSlit
-- statement:
--   The Euler–Poisson system for R, for all complex parameters and slit-plane nodes.
--   Neither distinct indices nor separated nodes are required.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerPoisson.lean#L17-L29
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerPoisson.lean#L17-L29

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

theorem DirichletTransform.carlsonEulerPoissonOperator_regCarlsonRSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (regCarlsonRSlit t b) = 0 := by sorry
