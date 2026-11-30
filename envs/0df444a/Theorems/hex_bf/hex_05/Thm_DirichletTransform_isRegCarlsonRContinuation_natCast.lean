-- Prove2me | Theorems.hex_bf.hex_05.Thm_DirichletTransform_isRegCarlsonRContinuation_natCast
-- name    : DirichletTransform.isRegCarlsonRContinuation_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:58.510424+00:00
-- url     : https://prove2.me/theorems/bf05c8f7-1f5a-51bd-a9f0-ef5892c9665e
-- title:
--   Dirichlet Transform: is Reg Carlson RContinuation nat Cast
-- statement:
--   At a natural exponent, the regularized R-polynomial supplies the entire continuation in
--   the Dirichlet parameters.  Thus the general R-function continuation extends, rather than
--   replaces, the polynomial theory of Section 5.7.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L113-L117
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L113-L117

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isRegCarlsonRContinuation_natCast (n : ℕ) (z : ι → ℂ) :
    IsRegCarlsonRContinuation (n : ℂ) z (regCarlsonR n z) := by sorry
