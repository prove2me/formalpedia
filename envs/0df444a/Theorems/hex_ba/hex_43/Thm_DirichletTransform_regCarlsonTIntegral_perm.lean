-- Prove2me | Theorems.hex_ba.hex_43.Thm_DirichletTransform_regCarlsonTIntegral_perm
-- name    : DirichletTransform.regCarlsonTIntegral_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:32:31.151061+00:00
-- url     : https://prove2.me/theorems/ba43fed2-421b-50cb-91a4-cd8b01b290c0
-- title:
--   Dirichlet Transform: reg Carlson TIntegral perm
-- statement:
--   Simultaneous permutation of parameters and variables leaves the native regularized
--   T-integral unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L116-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L116-L118

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonTIntegral_perm (b z : ι → ℂ) (σ : Equiv.Perm ι) :
    regCarlsonTIntegral (b ∘ σ) (z ∘ σ) = regCarlsonTIntegral b z := by sorry
