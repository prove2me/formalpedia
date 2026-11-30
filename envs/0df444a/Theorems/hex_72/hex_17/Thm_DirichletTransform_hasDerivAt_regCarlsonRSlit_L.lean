-- Prove2me | Theorems.hex_72.hex_17.Thm_DirichletTransform_hasDerivAt_regCarlsonRSlit_L
-- name    : DirichletTransform.hasDerivAt_regCarlsonRSlit_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:56:16.243737+00:00
-- url     : https://prove2.me/theorems/72174959-00e3-541a-aed4-293565b7ccf7
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson RSlit L
-- statement:
--   The Dirichlet Transform construction uses the has Deriv At reg Carlson RSlit L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L34-L37
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L34-L37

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

theorem DirichletTransform.hasDerivAt_regCarlsonRSlit_L (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    HasDerivAt (fun s => regCarlsonRSlit s b z) (regCarlsonLSlit t b z) t := by sorry
