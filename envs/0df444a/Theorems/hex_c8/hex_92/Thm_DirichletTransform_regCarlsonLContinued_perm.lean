-- Prove2me | Theorems.hex_c8.hex_92.Thm_DirichletTransform_regCarlsonLContinued_perm
-- name    : DirichletTransform.regCarlsonLContinued_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:09:34.935891+00:00
-- url     : https://prove2.me/theorems/c892a9fd-c448-5338-9614-5d1cb342e6c9
-- title:
--   Dirichlet Transform: reg Carlson LContinued perm
-- statement:
--   Equation (2.2), for arbitrary complex Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L51-L66
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L51-L66

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_perm (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (σ : Equiv.Perm ι) :
    regCarlsonLContinued t (z ∘ σ) (fun i => hz (σ i)) (b ∘ σ) =
      regCarlsonLContinued t z hz b := by sorry
