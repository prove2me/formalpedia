-- Prove2me | Theorems.hex_96.hex_51.Thm_DirichletTransform_hasLineDerivAt_dirichletChartDensity
-- name    : DirichletTransform.hasLineDerivAt_dirichletChartDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:41.435265+00:00
-- url     : https://prove2.me/theorems/9651a173-5eef-5ca9-80d6-de47f08fe16a
-- title:
--   Dirichlet Transform: has Line Deriv At dirichlet Chart Density
-- statement:
--   The Dirichlet Transform construction uses the has Line Deriv At dirichlet Chart Density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L115-L145
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean#L115-L145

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

theorem DirichletTransform.hasLineDerivAt_dirichletChartDensity (i : ι) (j : {j : ι // j ≠ i})
    (b : ι → ℂ) (hb : ∀ k, 2 < (b k).re) (x : {j : ι // j ≠ i} → ℝ) :
    HasLineDerivAt ℝ (dirichletChartDensity i b)
      (dirichletChartDensity i (b - Pi.single (j : ι) 1) x -
        dirichletChartDensity i (b - Pi.single i 1) x) x (Pi.single j 1) := by sorry
