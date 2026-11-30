-- Prove2me | Theorems.hex_8d.hex_40.Thm_DirichletTransform_sum_mul_carlsonPartialDeriv_regCarlsonLSlit
-- name    : DirichletTransform.sum_mul_carlsonPartialDeriv_regCarlsonLSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:39:15.281594+00:00
-- url     : https://prove2.me/theorems/8d40d47d-6d59-582a-9c1a-3fa426985d58
-- title:
--   Dirichlet Transform: sum mul carlson Partial Deriv reg Carlson LSlit
-- statement:
--   Equation (2.8): the Euler differential identity includes the R-term.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L136-L147
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L136-L147

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_mul_carlsonPartialDeriv_regCarlsonLSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ i, z i * carlsonPartialDeriv i (regCarlsonLSlit t b) z =
      t * regCarlsonLSlit t b z + regCarlsonRSlit t b z := by sorry
