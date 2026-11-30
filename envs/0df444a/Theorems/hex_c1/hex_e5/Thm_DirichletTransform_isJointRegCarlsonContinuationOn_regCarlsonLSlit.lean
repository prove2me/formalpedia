-- Prove2me | Theorems.hex_c1.hex_e5.Thm_DirichletTransform_isJointRegCarlsonContinuationOn_regCarlsonLSlit
-- name    : DirichletTransform.isJointRegCarlsonContinuationOn_regCarlsonLSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:59:41.510234+00:00
-- url     : https://prove2.me/theorems/c1e53493-b569-5f5b-be65-4866938979f6
-- title:
--   Dirichlet Transform: is Joint Reg Carlson Continuation On reg Carlson LSlit
-- statement:
--   The slit L-function is the domain-aware continuation of the power-logarithm kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L25-L36
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L25-L36

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isJointRegCarlsonContinuationOn_regCarlsonLSlit (t : ℂ) :
    IsJointRegCarlsonContinuationOn slitPlane (carlsonLKernel t)
      (fun p : (ι → ℂ) × (ι → ℂ) => regCarlsonLSlit t p.1 p.2) := by sorry
