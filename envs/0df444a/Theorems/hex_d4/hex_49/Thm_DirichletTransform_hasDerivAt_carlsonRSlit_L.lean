-- Prove2me | Theorems.hex_d4.hex_49.Thm_DirichletTransform_hasDerivAt_carlsonRSlit_L
-- name    : DirichletTransform.hasDerivAt_carlsonRSlit_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:29:35.730503+00:00
-- url     : https://prove2.me/theorems/d4492a08-23df-5b9f-be2e-a2ec3fc68961
-- title:
--   Dirichlet Transform: has Deriv At carlson RSlit L
-- statement:
--   Differentiating the ordinary R-function gives the ordinary L-function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L135-L138
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L135-L138

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_carlsonRSlit_L (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    HasDerivAt (fun s => carlsonRSlit s b z) (carlsonLSlit t b z) t := by sorry
