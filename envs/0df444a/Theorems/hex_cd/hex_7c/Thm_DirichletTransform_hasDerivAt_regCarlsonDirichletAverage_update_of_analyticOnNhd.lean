-- Prove2me | Theorems.hex_cd.hex_7c.Thm_DirichletTransform_hasDerivAt_regCarlsonDirichletAverage_update_of_analyticOnNhd
-- name    : DirichletTransform.hasDerivAt_regCarlsonDirichletAverage_update_of_analyticOnNhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:43.152718+00:00
-- url     : https://prove2.me/theorems/cd7cd849-ac80-4956-876d-3f640994502c
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson Dirichlet Average update of analytic On Nhd
-- statement:
--   Differentiation under a regularized Carlson average when the averaged function is
--   holomorphic on a convex neighborhood of all the nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L140-L176
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L140-L176

module
public import Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1000000

theorem DirichletTransform.hasDerivAt_regCarlsonDirichletAverage_update_of_analyticOnNhd
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i : ι) :
    HasDerivAt
      (fun w => regCarlsonDirichletAverage b (Function.update z i w) f)
      (regDirichletIntegral b
        (fun u => (u i : ℂ) * deriv f (carlsonAffineForm z u)))
      (z i) := by sorry
