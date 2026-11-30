-- Prove2me | Theorems.hex_66.hex_fa.Thm_DirichletTransform_dirichletChartDensity_mul_eq_indicator
-- name    : DirichletTransform.dirichletChartDensity_mul_eq_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:08.637673+00:00
-- url     : https://prove2.me/theorems/66faed08-bbf7-4ab8-b32b-f3052711d687
-- title:
--   Dirichlet Transform: dirichlet Chart Density mul eq indicator
-- statement:
--   The Dirichlet Transform construction uses the dirichlet Chart Density mul eq indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L68-L80
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L68-L80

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

theorem DirichletTransform.dirichletChartDensity_mul_eq_indicator (i : ι) (b : ι → ℂ)
    (f : (ι → ℝ) → ℂ) :
    (fun x => dirichletChartDensity i b x * f (stdSimplexCoordMap i x)) =
      (stdSimplexFreeCoords (R := ℝ) i).indicator
        (fun x => regDirichletDensity b (stdSimplexCoordMap i x) *
          f (stdSimplexCoordMap i x)) := by sorry
