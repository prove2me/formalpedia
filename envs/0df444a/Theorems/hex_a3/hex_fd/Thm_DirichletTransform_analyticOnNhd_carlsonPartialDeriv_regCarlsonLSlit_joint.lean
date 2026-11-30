-- Prove2me | Theorems.hex_a3.hex_fd.Thm_DirichletTransform_analyticOnNhd_carlsonPartialDeriv_regCarlsonLSlit_joint
-- name    : DirichletTransform.analyticOnNhd_carlsonPartialDeriv_regCarlsonLSlit_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:27:44.968947+00:00
-- url     : https://prove2.me/theorems/a3fd7793-c2a1-5a16-8372-9ad73eff1eec
-- title:
--   Dirichlet Transform: analytic On Nhd carlson Partial Deriv reg Carlson LSlit joint
-- statement:
--   A node derivative is jointly holomorphic in all arguments of L.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L25-L45
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L25-L45

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonPartialDeriv_regCarlsonLSlit_joint (i : ι) :
    AnalyticOnNhd ℂ (fun p : Option (ι ⊕ ι) → ℂ =>
      carlsonPartialDeriv i (regCarlsonLSlit (p none) (fun j => p (some (.inl j))))
        (fun j => p (some (.inr j))))
      {p | (fun j => p (some (.inr j))) ∈ carlsonRSlitDomain} := by sorry
