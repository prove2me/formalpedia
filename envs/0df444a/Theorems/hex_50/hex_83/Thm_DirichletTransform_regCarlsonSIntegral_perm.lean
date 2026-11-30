-- Prove2me | Theorems.hex_50.hex_83.Thm_DirichletTransform_regCarlsonSIntegral_perm
-- name    : DirichletTransform.regCarlsonSIntegral_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:01:15.853616+00:00
-- url     : https://prove2.me/theorems/50839a5c-c595-5bf8-9e07-dfc3074c3051
-- title:
--   Dirichlet Transform: reg Carlson SIntegral perm
-- statement:
--   Simultaneous permutation of the Dirichlet parameters and variables leaves the native
--   regularized `S` integral unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean#L17-L19
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean#L17-L19

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_7f.hex_8b.Def_Carlson_S_Properties
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonSIntegral_perm (b z : ι → ℂ) (σ : Equiv.Perm ι) :
    regCarlsonSIntegral (b ∘ σ) (z ∘ σ) = regCarlsonSIntegral b z := by sorry
