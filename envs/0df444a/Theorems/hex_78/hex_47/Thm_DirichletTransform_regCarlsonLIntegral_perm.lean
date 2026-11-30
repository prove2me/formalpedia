-- Prove2me | Theorems.hex_78.hex_47.Thm_DirichletTransform_regCarlsonLIntegral_perm
-- name    : DirichletTransform.regCarlsonLIntegral_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:56.820341+00:00
-- url     : https://prove2.me/theorems/7847117c-5be4-5107-8b99-cebadd3d30f3
-- title:
--   Dirichlet Transform: reg Carlson LIntegral perm
-- statement:
--   Equation (2.2), for the native regularized integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean#L62-L64
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean#L62-L64

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLIntegral_perm (t : ℂ) (b z : ι → ℂ) (σ : Equiv.Perm ι) :
    regCarlsonLIntegral t (b ∘ σ) (z ∘ σ) = regCarlsonLIntegral t b z := by sorry
