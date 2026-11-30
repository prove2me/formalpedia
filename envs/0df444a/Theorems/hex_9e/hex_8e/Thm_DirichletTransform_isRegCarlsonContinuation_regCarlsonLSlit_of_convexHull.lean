-- Prove2me | Theorems.hex_9e.hex_8e.Thm_DirichletTransform_isRegCarlsonContinuation_regCarlsonLSlit_of_convexHull
-- name    : DirichletTransform.isRegCarlsonContinuation_regCarlsonLSlit_of_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:01:03.512359+00:00
-- url     : https://prove2.me/theorems/9e8e9f07-254f-5ff9-8f02-01e4fbb2abe3
-- title:
--   Dirichlet Transform: is Reg Carlson Continuation reg Carlson LSlit of convex Hull
-- statement:
--   Entire-parameter characterization at every native-admissible slit tuple.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L39-L42
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean#L39-L42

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

theorem DirichletTransform.isRegCarlsonContinuation_regCarlsonLSlit_of_convexHull (t : ℂ)
    {z : ι → ℂ} (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    IsRegCarlsonContinuation (carlsonLKernel t) z (fun b => regCarlsonLSlit t b z) := by sorry
