-- Prove2me | Theorems.hex_c4.hex_7d.Thm_DirichletTransform_regCarlsonLSlit_tangent_sub
-- name    : DirichletTransform.regCarlsonLSlit_tangent_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:33:56.964283+00:00
-- url     : https://prove2.me/theorems/c47d5862-e495-5796-ab7f-0105ca7116bf
-- title:
--   Dirichlet Transform: reg Carlson LSlit tangent sub
-- statement:
--   Equation (3.7), with its R-term and without parameter restrictions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L112-L130
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L112-L130

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_tangent_sub (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    (z i - z j) * (t * regCarlsonLSlit (t - 1) b z + regCarlsonRSlit (t - 1) b z) =
      regCarlsonLSlit t (b - Pi.single j 1) z - regCarlsonLSlit t (b - Pi.single i 1) z := by sorry
