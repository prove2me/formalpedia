-- Prove2me | Theorems.hex_91.hex_d9.Thm_DirichletTransform_analyticOnNhd_exp_carlsonAffineForm
-- name    : DirichletTransform.analyticOnNhd_exp_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:14:35.448085+00:00
-- url     : https://prove2.me/theorems/91d9d04b-bc43-5d4a-8b3b-fb32aa190fb5
-- title:
--   Dirichlet Transform: analytic On Nhd exp carlson Affine Form
-- statement:
--   For each simplex point, the exponential Carlson kernel is entire in all `z` variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L23-L30
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L23-L30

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

theorem DirichletTransform.analyticOnNhd_exp_carlsonAffineForm (u : ι → ℝ) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ exp (carlsonAffineForm z u)) Set.univ := by sorry
