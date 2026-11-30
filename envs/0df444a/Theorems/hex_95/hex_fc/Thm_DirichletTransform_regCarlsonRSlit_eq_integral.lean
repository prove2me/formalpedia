-- Prove2me | Theorems.hex_95.hex_fc.Thm_DirichletTransform_regCarlsonRSlit_eq_integral
-- name    : DirichletTransform.regCarlsonRSlit_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:46:57.794069+00:00
-- url     : https://prove2.me/theorems/95fcd860-8a0c-49f6-a04f-ba8487c390d1
-- title:
--   Dirichlet Transform: reg Carlson RSlit eq integral
-- statement:
--   The slit continuation agrees with the native simplex integral wherever the latter
--   was already used to define Carlson's principal branch.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L156-L159
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L156-L159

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

theorem DirichletTransform.regCarlsonRSlit_eq_integral (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRSlit t b z = regCarlsonRIntegral t b z := by sorry
