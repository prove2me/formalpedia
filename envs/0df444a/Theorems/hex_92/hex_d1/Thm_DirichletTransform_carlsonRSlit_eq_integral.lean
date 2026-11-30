-- Prove2me | Theorems.hex_92.hex_d1.Thm_DirichletTransform_carlsonRSlit_eq_integral
-- name    : DirichletTransform.carlsonRSlit_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:07.563416+00:00
-- url     : https://prove2.me/theorems/92d1e7e6-e515-54de-abe6-7510979c5066
-- title:
--   Dirichlet Transform: carlson RSlit eq integral
-- statement:
--   The Dirichlet Transform construction uses the carlson RSlit eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L161-L164
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L161-L164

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

theorem DirichletTransform.carlsonRSlit_eq_integral (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    carlsonRSlit t b z = carlsonRIntegral t b z := by sorry
