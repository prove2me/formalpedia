-- Prove2me | Theorems.hex_bc.hex_aa.Thm_DirichletTransform_dirichletChartDensity_lower
-- name    : DirichletTransform.dirichletChartDensity_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:36:56.418408+00:00
-- url     : https://prove2.me/theorems/bcaa7a8d-20d4-53e4-aba6-d01537ab7cc4
-- title:
--   Dirichlet Transform: dirichlet Chart Density lower
-- statement:
--   The Dirichlet Transform construction uses the dirichlet Chart Density lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L103-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L103-L113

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

theorem DirichletTransform.dirichletChartDensity_lower (i k : ι) (b : ι → ℂ)
    (x : {j : ι // j ≠ i} → ℝ) :
    dirichletChartDensity i (b - Pi.single k 1) x =
      positiveGammaPower (b k - 1) (stdSimplexCoordMap i x k) *
        ∏ l ∈ Finset.univ.erase k, positiveGammaPower (b l) (stdSimplexCoordMap i x l) := by sorry
