-- Prove2me | Theorems.hex_64.hex_6e.Thm_DirichletTransform_carlsonPartialDeriv_eq_partialDeriv
-- name    : DirichletTransform.carlsonPartialDeriv_eq_partialDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:14.087057+00:00
-- url     : https://prove2.me/theorems/646e1c1a-d16f-584a-abf7-313f86d981ec
-- title:
--   Dirichlet Transform: carlson Partial Deriv eq partial Deriv
-- statement:
--   Carlson's coordinate derivative is the scalar specialization of the SCV derivative.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L94-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L94-L95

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
omit [Fintype ι]

theorem DirichletTransform.carlsonPartialDeriv_eq_partialDeriv (i : ι) (G : (ι → ℂ) → ℂ) :
    carlsonPartialDeriv i G = SeveralComplexVariables.partialDeriv i G := by sorry
