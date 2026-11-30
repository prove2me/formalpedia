-- Prove2me | Theorems.hex_4d.hex_c6.Thm_Gleason_IsFrameFunction_neg_apply
-- name    : Gleason.IsFrameFunction.neg_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:53:26.315083+00:00
-- url     : https://prove2.me/theorems/4dc65628-c985-4c74-a02a-007abcf0335c
-- title:
--   Is Frame Function: neg apply
-- statement:
--   **P2.** `f (−s) = f s` on the sphere.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L203-L211
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L203-L211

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

theorem Gleason.IsFrameFunction.neg_apply (hf : IsFrameFunction ℝ f W) {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) :
    f (-s) = f s := by sorry
