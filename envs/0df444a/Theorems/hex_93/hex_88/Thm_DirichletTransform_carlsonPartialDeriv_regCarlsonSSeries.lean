-- Prove2me | Theorems.hex_93.hex_88.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonSSeries
-- name    : DirichletTransform.carlsonPartialDeriv_regCarlsonSSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:26.18213+00:00
-- url     : https://prove2.me/theorems/93880b85-a449-596b-bee9-a97e9c6011be
-- title:
--   Dirichlet Transform: carlson Partial Deriv reg Carlson SSeries
-- statement:
--   Carlson's differentiation formula for the analytically continued `S` function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Deriv.lean#L16-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Deriv.lean#L16-L62

module
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
public import Definitions.hex_e4.hex_27.Def_Carlson_S_Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonPartialDeriv_regCarlsonSSeries (i : ι) (z b : ι → ℂ) :
    carlsonPartialDeriv i (fun z => regCarlsonSSeries z b) z =
      b i * regCarlsonSSeries z (addDirichletUnit b i) := by sorry
