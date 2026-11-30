-- Prove2me | Theorems.hex_6b.hex_06.Thm_DirichletTransform_analyticOnNhd_carlsonPartialDeriv_regCarlsonRSlit_joint
-- name    : DirichletTransform.analyticOnNhd_carlsonPartialDeriv_regCarlsonRSlit_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:14.928048+00:00
-- url     : https://prove2.me/theorems/6b065fa0-8158-54aa-878d-c81cef84fd73
-- title:
--   Dirichlet Transform: analytic On Nhd carlson Partial Deriv reg Carlson RSlit joint
-- statement:
--   A coordinate derivative of R is jointly holomorphic in all its arguments.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L26-L46
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L26-L46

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

theorem DirichletTransform.analyticOnNhd_carlsonPartialDeriv_regCarlsonRSlit_joint (i : ι) :
    AnalyticOnNhd ℂ (fun p : Option (ι ⊕ ι) → ℂ =>
      carlsonPartialDeriv i (regCarlsonRSlit (p none) (fun j => p (some (.inl j))))
        (fun j => p (some (.inr j))))
      {p | (fun j => p (some (.inr j))) ∈ carlsonRSlitDomain} := by sorry
