-- Prove2me | Theorems.hex_ae.hex_15.Thm_DirichletTransform_dirichletChartDensity_eq
-- name    : DirichletTransform.dirichletChartDensity_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:21.227052+00:00
-- url     : https://prove2.me/theorems/ae15fc67-8ab1-5399-ad33-f731146348f3
-- title:
--   Dirichlet Transform: dirichlet Chart Density eq
-- statement:
--   The Dirichlet Transform construction uses the dirichlet Chart Density eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L52-L55
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L52-L55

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

theorem DirichletTransform.dirichletChartDensity_eq (i : ι) (b : ι → ℂ)
    (x : {j : ι // j ≠ i} → ℝ) :
    dirichletChartDensity i b x = regDirichletDensity b (stdSimplexCoordMap i x) := by sorry
