-- Prove2me | Theorems.hex_a6.hex_50.Thm_DirichletTransform_regDirichletIntegral_power_partition
-- name    : DirichletTransform.regDirichletIntegral_power_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:49.002438+00:00
-- url     : https://prove2.me/theorems/a650ff88-66d7-5ca5-9e4f-3e3930114e07
-- title:
--   Dirichlet Transform: reg Dirichlet Integral power partition
-- statement:
--   The Dirichlet Transform construction uses the reg Dirichlet Integral power partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L425-L457
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L425-L457

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regDirichletIntegral_power_partition {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) (M : ℕ) :
    regDirichletIntegral b f =
      ∑ i, (ascPochhammer ℂ M).eval (b i) *
        regDirichletIntegral (b + Pi.single i (M : ℂ))
          (fun u => f u / powerPartitionDenom M u) := by sorry
