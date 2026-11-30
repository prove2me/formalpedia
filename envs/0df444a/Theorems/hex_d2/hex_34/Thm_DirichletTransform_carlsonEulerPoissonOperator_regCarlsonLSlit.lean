-- Prove2me | Theorems.hex_d2.hex_34.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonLSlit
-- name    : DirichletTransform.carlsonEulerPoissonOperator_regCarlsonLSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:34.435582+00:00
-- url     : https://prove2.me/theorems/d23475b1-e991-52d6-9d9c-76877e2780ef
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator reg Carlson LSlit
-- statement:
--   Carlson (1987), (2.7), without convergence restrictions or node-separation assumptions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/EulerPoisson.lean#L87-L100
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/EulerPoisson.lean#L87-L100

module
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
public import Definitions.hex_9c.hex_cd.Def_Carlson_L_EulerPoisson
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonEulerPoissonOperator_regCarlsonLSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (regCarlsonLSlit t b) = 0 := by sorry
