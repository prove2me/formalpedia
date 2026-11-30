-- Prove2me | Theorems.hex_7f.hex_d4.Thm_DirichletTransform_sum_mul_carlsonPartialDeriv_regCarlsonLIntegral
-- name    : DirichletTransform.sum_mul_carlsonPartialDeriv_regCarlsonLIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:25:39.115899+00:00
-- url     : https://prove2.me/theorems/7fd4970a-e6d1-438e-9f7d-1f38af8c438b
-- title:
--   Dirichlet Transform: sum mul carlson Partial Deriv reg Carlson LIntegral
-- statement:
--   Equation (2.8): Euler's identity has the inhomogeneous term R.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L93-L105
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L93-L105

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_mul_carlsonPartialDeriv_regCarlsonLIntegral (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    ∑ i, z i * carlsonPartialDeriv i (regCarlsonLIntegral t b) z =
      t * regCarlsonLIntegral t b z + regCarlsonRIntegral t b z := by sorry
