-- Prove2me | Theorems.hex_56.hex_9b.Thm_DirichletTransform_tendsto_cpow_mul_carlsonRayProduct_atTop
-- name    : DirichletTransform.tendsto_cpow_mul_carlsonRayProduct_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:06:36.161093+00:00
-- url     : https://prove2.me/theorems/569bebed-67e5-40c1-bb11-c5a5594c8e92
-- title:
--   Dirichlet Transform: tendsto cpow mul carlson Ray Product at Top
-- statement:
--   A power times a ray product tends to zero when its total growth exponent is negative.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L113-L128
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L113-L128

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

theorem DirichletTransform.tendsto_cpow_mul_carlsonRayProduct_atTop (a : ℂ) (c : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    (ha : a.re + (∑ i, c i).re < 0) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ a * carlsonRayProduct c z x) atTop (𝓝 0) := by sorry
