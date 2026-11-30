-- Prove2me | Theorems.hex_82.hex_25.Thm_DirichletTransform_regCarlsonRSlit_add_one_eq_sum_mul_addDirichletUnit
-- name    : DirichletTransform.regCarlsonRSlit_add_one_eq_sum_mul_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:52:14.257704+00:00
-- url     : https://prove2.me/theorems/8225c8cb-8c90-5f99-bff8-06900fee9385
-- title:
--   Dirichlet Transform: reg Carlson RSlit add one eq sum mul add Dirichlet Unit
-- statement:
--   The second associated relation on the full node domain, without parameter exceptions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L195-L208
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L195-L208

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRSlit_add_one_eq_sum_mul_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonRSlit (t + 1) b z =
      ∑ i, b i * z i * regCarlsonRSlit t (addDirichletUnit b i) z := by sorry
