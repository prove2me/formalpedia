-- Prove2me | Theorems.hex_7d.hex_37.Thm_DirichletTransform_analyticOnNhd_cpow_carlsonAffineForm
-- name    : DirichletTransform.analyticOnNhd_cpow_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:14.536031+00:00
-- url     : https://prove2.me/theorems/7d378322-1dc1-500a-933f-de43bc6b0756
-- title:
--   Dirichlet Transform: analytic On Nhd cpow carlson Affine Form
-- statement:
--   For a fixed simplex point, Carlson's power kernel is analytic in all variables throughout
--   the right-half-plane domain. This is the pointwise input to the analyticity in Theorem 5.9-2.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L28-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L28-L44

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_cpow_carlsonAffineForm (t : ℂ) (u : ι → ℝ)
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ carlsonAffineForm z u ^ t)
      carlsonRVariableDomain := by sorry
