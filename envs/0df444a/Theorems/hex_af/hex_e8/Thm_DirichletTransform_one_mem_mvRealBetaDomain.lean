-- Prove2me | Theorems.hex_af.hex_e8.Thm_DirichletTransform_one_mem_mvRealBetaDomain
-- name    : DirichletTransform.one_mem_mvRealBetaDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:12:17.26435+00:00
-- url     : https://prove2.me/theorems/afe8cc46-0e09-5c1a-b9fb-676f8e47716e
-- title:
--   Dirichlet Transform: one mem mv Real Beta Domain
-- statement:
--   The unweighted Dirichlet parameters belong to the positive real parameter domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L49-L51
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L49-L51

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.one_mem_mvRealBetaDomain : (fun _ : ι ↦ (1 : ℝ)) ∈ mvRealBetaDomain := by sorry
