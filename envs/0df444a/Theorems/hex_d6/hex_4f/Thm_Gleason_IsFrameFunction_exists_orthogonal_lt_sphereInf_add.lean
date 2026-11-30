-- Prove2me | Theorems.hex_d6.hex_4f.Thm_Gleason_IsFrameFunction_exists_orthogonal_lt_sphereInf_add
-- name    : Gleason.IsFrameFunction.exists_orthogonal_lt_sphereInf_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:25:00.636071+00:00
-- url     : https://prove2.me/theorems/d64f47ca-686e-5085-92d8-af35461ba6fc
-- title:
--   Is Frame Function: exists orthogonal lt sphere Inf add
-- statement:
--   **P4 in `sup`/`inf` form.** For a bounded frame function, `f s > sup f − ξ` gives a unit
--   `t ⟂ s` with `f t < inf f + ξ`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L335-L340
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L335-L340

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem Gleason.IsFrameFunction.exists_orthogonal_lt_sphereInf_add {W M : ℝ}
    (hf : IsFrameFunction ℝ f W) (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    {ξ : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) (hfs : sphereSup f - ξ < f s) :
    ∃ t : EuclideanSpace ℝ (Fin 3), ‖t‖ = 1 ∧ ⟪s, t⟫_ℝ = 0 ∧ f t < sphereInf f + ξ := by sorry
