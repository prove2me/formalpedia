-- Prove2me | Theorems.hex_64.hex_19.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonLSlit
-- name    : DirichletTransform.carlsonPartialDeriv_regCarlsonLSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:27:44.205356+00:00
-- url     : https://prove2.me/theorems/6419f21d-96e8-5149-b50e-656eabb90cb9
-- title:
--   Dirichlet Transform: carlson Partial Deriv reg Carlson LSlit
-- statement:
--   Carlson (1987), (3.5), on the entire parameter domain and the full node slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L107-L120
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L107-L120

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

theorem DirichletTransform.carlsonPartialDeriv_regCarlsonLSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    carlsonPartialDeriv i (regCarlsonLSlit t b) z =
      b i * (t * regCarlsonLSlit (t - 1) (addDirichletUnit b i) z +
        regCarlsonRSlit (t - 1) (addDirichletUnit b i) z) := by sorry
