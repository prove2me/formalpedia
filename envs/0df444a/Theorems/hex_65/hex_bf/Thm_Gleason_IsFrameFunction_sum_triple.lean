-- Prove2me | Theorems.hex_65.hex_bf.Thm_Gleason_IsFrameFunction_sum_triple
-- name    : Gleason.IsFrameFunction.sum_triple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:27:18.665675+00:00
-- url     : https://prove2.me/theorems/65bf7e16-b012-4600-a7a2-5ea49dbf4ba9
-- title:
--   Is Frame Function: sum triple
-- statement:
--   **The frame identity for any orthonormal triple** (not only for `OrthonormalBasis`
--   values).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L189-L192
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L189-L192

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
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}

theorem Gleason.IsFrameFunction.sum_triple (hf : IsFrameFunction ℝ f W) {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : Orthonormal ℝ v) : ∑ i, f (v i) = W := by sorry
