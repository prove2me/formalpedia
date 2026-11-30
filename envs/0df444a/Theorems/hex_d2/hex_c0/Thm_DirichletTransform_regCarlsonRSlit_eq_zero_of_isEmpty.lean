-- Prove2me | Theorems.hex_d2.hex_c0.Thm_DirichletTransform_regCarlsonRSlit_eq_zero_of_isEmpty
-- name    : DirichletTransform.regCarlsonRSlit_eq_zero_of_isEmpty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:15:58.33875+00:00
-- url     : https://prove2.me/theorems/d2c001c6-6efa-589a-9748-d1b542657102
-- title:
--   Dirichlet Transform: reg Carlson RSlit eq zero of is Empty
-- statement:
--   The empty-index convention is preserved by the node continuation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L211-L214
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L211-L214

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

theorem DirichletTransform.regCarlsonRSlit_eq_zero_of_isEmpty [IsEmpty ι] (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) : regCarlsonRSlit t b z = 0 := by sorry
