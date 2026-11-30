-- Prove2me | Theorems.hex_b4.hex_58.Thm_DirichletTransform_tendsto_carlsonRayProduct_scaled
-- name    : DirichletTransform.tendsto_carlsonRayProduct_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:34:20.336764+00:00
-- url     : https://prove2.me/theorems/b4586d1a-98e0-56d1-a466-4bf4848a1733
-- title:
--   Dirichlet Transform: tendsto carlson Ray Product scaled
-- statement:
--   After removing its power growth, the ray product has a finite limit.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L50-L59
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L50-L59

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

theorem DirichletTransform.tendsto_carlsonRayProduct_scaled (c : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    Tendsto (fun x : ℝ => ∏ i, ((x : ℂ)⁻¹ + z i) ^ (c i)) atTop
      (𝓝 (∏ i, (z i) ^ (c i))) := by sorry
