-- Prove2me | Theorems.hex_50.hex_6e.Thm_DirichletTransform_carlsonLSlit_eq_integral_of_convexHull
-- name    : DirichletTransform.carlsonLSlit_eq_integral_of_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:29:57.725032+00:00
-- url     : https://prove2.me/theorems/506e8591-a134-5ace-b0df-c73ef9bbcac4
-- title:
--   Dirichlet Transform: carlson LSlit eq integral of convex Hull
-- statement:
--   Native agreement with the ordinary L-normalization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L51-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L51-L54

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
public import Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonLSlit_eq_integral_of_convexHull (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    carlsonLSlit t b z = carlsonLIntegral t b z := by sorry
