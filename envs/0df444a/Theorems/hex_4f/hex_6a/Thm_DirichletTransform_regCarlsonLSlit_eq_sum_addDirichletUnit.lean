-- Prove2me | Theorems.hex_4f.hex_6a.Thm_DirichletTransform_regCarlsonLSlit_eq_sum_addDirichletUnit
-- name    : DirichletTransform.regCarlsonLSlit_eq_sum_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:22:12.392146+00:00
-- url     : https://prove2.me/theorems/4f6af883-1edf-5686-aed8-9d629cd2d262
-- title:
--   Dirichlet Transform: reg Carlson LSlit eq sum add Dirichlet Unit
-- statement:
--   Equation (3.1) on slit-plane nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L24-L33
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L24-L33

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

theorem DirichletTransform.regCarlsonLSlit_eq_sum_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonLSlit t b z = ∑ i, b i * regCarlsonLSlit t (addDirichletUnit b i) z := by sorry
