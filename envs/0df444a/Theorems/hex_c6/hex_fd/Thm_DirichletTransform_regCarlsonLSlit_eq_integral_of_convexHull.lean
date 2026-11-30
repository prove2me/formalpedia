-- Prove2me | Theorems.hex_c6.hex_fd.Thm_DirichletTransform_regCarlsonLSlit_eq_integral_of_convexHull
-- name    : DirichletTransform.regCarlsonLSlit_eq_integral_of_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:15:48.77711+00:00
-- url     : https://prove2.me/theorems/c6fd65d1-7080-5eae-9627-9396a563d9a0
-- title:
--   Dirichlet Transform: reg Carlson LSlit eq integral of convex Hull
-- statement:
--   Native L-integral agreement wherever the whole node convex hull avoids the cut.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L45-L48
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L45-L48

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

theorem DirichletTransform.regCarlsonLSlit_eq_integral_of_convexHull (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    regCarlsonLSlit t b z = regCarlsonLIntegral t b z := by sorry
