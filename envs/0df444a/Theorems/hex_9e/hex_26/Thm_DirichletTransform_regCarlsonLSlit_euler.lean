-- Prove2me | Theorems.hex_9e.hex_26.Thm_DirichletTransform_regCarlsonLSlit_euler
-- name    : DirichletTransform.regCarlsonLSlit_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:29:47.56613+00:00
-- url     : https://prove2.me/theorems/9e26bb13-a815-5fb0-9e25-0608d6971baa
-- title:
--   Dirichlet Transform: reg Carlson LSlit euler
-- statement:
--   Equation (2.6): Euler inversion on the full slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L74-L88
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L74-L88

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

theorem DirichletTransform.regCarlsonLSlit_euler (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonLSlit t b z =
      -(∏ i, z i ^ (-b i)) * regCarlsonLSlit (-(∑ i, b i) - t) b (fun i => (z i)⁻¹) := by sorry
