-- Prove2me | Theorems.hex_7b.hex_0e.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonSIntegral
-- name    : DirichletTransform.carlsonPartialDeriv_regCarlsonSIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:56:43.261053+00:00
-- url     : https://prove2.me/theorems/7b0e3fff-87cd-5440-9cf8-5c67aabb3f10
-- title:
--   Dirichlet Transform: carlson Partial Deriv reg Carlson SIntegral
-- statement:
--   Carlson's coordinate differentiation formula for the regularized native `S` integral:
--   differentiation in `z i` raises the corresponding Dirichlet parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L55-L61
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L55-L61

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonPartialDeriv_regCarlsonSIntegral
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (i : ι) :
    carlsonPartialDeriv i (regCarlsonSIntegral b) z =
      b i * regCarlsonSIntegral (addDirichletUnit b i) z := by sorry
