-- Prove2me | Theorems.hex_da.hex_7e.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonDirichletAverage
-- name    : DirichletTransform.carlsonPartialDeriv_regCarlsonDirichletAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:16:51.170962+00:00
-- url     : https://prove2.me/theorems/da7ee479-f844-5b44-a979-f94507de91fd
-- title:
--   Dirichlet Transform: carlson Partial Deriv reg Carlson Dirichlet Average
-- statement:
--   Regularized form of Carlson's relation 5.6-1(5): differentiating with respect to `z i`
--   produces the associated average with parameter `b i` increased by one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L195-L206
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L195-L206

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

theorem DirichletTransform.carlsonPartialDeriv_regCarlsonDirichletAverage
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (i : ι)
    {f f' : ℂ → ℂ} (hf : ∀ w, HasDerivAt f (f' w) w)
    (hf'_continuous : Continuous f') {C : ℝ}
    (hf'_bound : ∀ w, ‖f' w‖ ≤ C) :
    carlsonPartialDeriv i (fun z ↦ regCarlsonDirichletAverage b z f) z =
      b i * regCarlsonDirichletAverage (addDirichletUnit b i) z f' := by sorry
