-- Prove2me | Theorems.hex_71.hex_d1.Thm_DirichletTransform_carlsonRSlitDomain_inv
-- name    : DirichletTransform.carlsonRSlitDomain_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:45.11654+00:00
-- url     : https://prove2.me/theorems/71d1cff8-164a-563c-8ec7-2a466e066f2c
-- title:
--   Dirichlet Transform: carlson RSlit Domain inv
-- statement:
--   Taking coordinatewise reciprocals preserves the full principal-branch node domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean#L61-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean#L61-L67

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
set_option autoImplicit true
@[expose] public section
open Complex
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.carlsonRSlitDomain_inv {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    (fun i => (z i)⁻¹) ∈ carlsonRSlitDomain := by sorry
