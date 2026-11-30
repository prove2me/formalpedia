-- Prove2me | Theorems.hex_65.hex_12.Thm_DirichletTransform_hasDerivAt_cpow_mul_carlsonRayProduct
-- name    : DirichletTransform.hasDerivAt_cpow_mul_carlsonRayProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:07:09.358116+00:00
-- url     : https://prove2.me/theorems/6512f1ca-ccb8-59c7-8fb7-89a5df1fadca
-- title:
--   Dirichlet Transform: has Deriv At cpow mul carlson Ray Product
-- statement:
--   Differentiation under the branch-safe positive-ray hypotheses.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L137-L172
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L137-L172

module
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
public import Mathlib.Analysis.MellinTransform
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Asymptotics
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_cpow_mul_carlsonRayProduct (a : ℂ) (c : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ a * carlsonRayProduct c z x)
      (carlsonRayDerivative a c z x) x := by sorry
