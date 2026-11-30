-- Prove2me | Theorems.hex_8b.hex_4e.Thm_DirichletTransform_hasDerivAt_regCarlsonRSlit_update
-- name    : DirichletTransform.hasDerivAt_regCarlsonRSlit_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:44:37.549523+00:00
-- url     : https://prove2.me/theorems/8b4e3091-31e7-5239-8a66-bac7d985a9a5
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson RSlit update
-- statement:
--   The first derivative as a one-variable slice, without a convergence hypothesis.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L115-L121
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L115-L121

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonRSlit_update (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    HasDerivAt (fun w => regCarlsonRSlit t b (Function.update z i w))
      (t * b i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z) (z i) := by sorry
