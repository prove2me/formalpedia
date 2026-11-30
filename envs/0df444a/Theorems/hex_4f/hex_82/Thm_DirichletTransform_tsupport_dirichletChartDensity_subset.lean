-- Prove2me | Theorems.hex_4f.hex_82.Thm_DirichletTransform_tsupport_dirichletChartDensity_subset
-- name    : DirichletTransform.tsupport_dirichletChartDensity_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:36:03.754079+00:00
-- url     : https://prove2.me/theorems/4f8269d2-110e-4b05-9f40-4b7025527523
-- title:
--   Dirichlet Transform: tsupport dirichlet Chart Density subset
-- statement:
--   The Dirichlet Transform construction uses the tsupport dirichlet Chart Density subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L57-L66
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L57-L66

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

theorem DirichletTransform.tsupport_dirichletChartDensity_subset (i : ι) (b : ι → ℂ) :
    tsupport (dirichletChartDensity i b) ⊆
      stdSimplexCoordMap i ⁻¹' Convexity.StdSimplex.coordinateSet ℝ ι := by sorry
