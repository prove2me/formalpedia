-- Prove2me | Theorems.hex_95.hex_d2.Thm_DirichletTransform_regCarlsonRSlit_eq_sum_addDirichletUnit
-- name    : DirichletTransform.regCarlsonRSlit_eq_sum_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:45:42.369649+00:00
-- url     : https://prove2.me/theorems/95d202e0-e8a3-5027-8b1f-acedce603d0d
-- title:
--   Dirichlet Transform: reg Carlson RSlit eq sum add Dirichlet Unit
-- statement:
--   The first associated relation on the full node domain, without parameter exceptions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L182-L192
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L182-L192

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

theorem DirichletTransform.regCarlsonRSlit_eq_sum_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonRSlit t b z = ∑ i, b i * regCarlsonRSlit t (addDirichletUnit b i) z := by sorry
