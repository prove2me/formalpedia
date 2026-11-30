-- Prove2me | Theorems.hex_74.hex_e2.Thm_DirichletTransform_regCarlsonLSlit_perm
-- name    : DirichletTransform.regCarlsonLSlit_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:34:56.27552+00:00
-- url     : https://prove2.me/theorems/74e24c39-81e6-5532-b222-da8375e05242
-- title:
--   Dirichlet Transform: reg Carlson LSlit perm
-- statement:
--   Simultaneous permutation of nodes and parameters leaves L unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L62-L76
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L62-L76

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_53.hex_c9.Def_Carlson_L_SlitProperties
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_perm (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) (σ : Equiv.Perm ι) :
    regCarlsonLSlit t (b ∘ σ) (z ∘ σ) = regCarlsonLSlit t b z := by sorry
