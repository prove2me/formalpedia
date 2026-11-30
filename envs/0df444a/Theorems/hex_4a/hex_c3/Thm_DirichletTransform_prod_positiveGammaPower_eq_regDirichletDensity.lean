-- Prove2me | Theorems.hex_4a.hex_c3.Thm_DirichletTransform_prod_positiveGammaPower_eq_regDirichletDensity
-- name    : DirichletTransform.prod_positiveGammaPower_eq_regDirichletDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:34:46.249974+00:00
-- url     : https://prove2.me/theorems/4ac3a957-c4ac-5ca5-848d-8e2b5a6c96f1
-- title:
--   Dirichlet Transform: prod positive Gamma Power eq reg Dirichlet Density
-- statement:
--   The Dirichlet Transform construction uses the prod positive Gamma Power eq reg Dirichlet Density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L40-L50
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L40-L50

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.prod_positiveGammaPower_eq_regDirichletDensity (b : ι → ℂ)
    (u : ι → ℝ) (hu : ∑ j, u j = 1) :
    (∏ j, positiveGammaPower (b j) (u j)) = regDirichletDensity b u := by sorry
