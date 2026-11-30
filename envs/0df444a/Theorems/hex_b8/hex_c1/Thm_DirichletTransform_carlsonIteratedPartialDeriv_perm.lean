-- Prove2me | Theorems.hex_b8.hex_c1.Thm_DirichletTransform_carlsonIteratedPartialDeriv_perm
-- name    : DirichletTransform.carlsonIteratedPartialDeriv_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:13:51.574745+00:00
-- url     : https://prove2.me/theorems/b8c1e749-f8db-5cb3-869b-0bc3889d4c62
-- title:
--   Dirichlet Transform: carlson Iterated Partial Deriv perm
-- statement:
--   Mixed Carlson derivatives of a holomorphic function are independent of their order.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L145-L149
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L145-L149

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonIteratedPartialDeriv_perm {U : Set (ι → ℂ)} {G : (ι → ℂ) → ℂ}
    (hG : AnalyticOnNhd ℂ G U) (hU : IsOpen U) {is js : List ι} (h : is.Perm js) :
    Set.EqOn (carlsonIteratedPartialDeriv is G) (carlsonIteratedPartialDeriv js G) U := by sorry
