-- Prove2me | Theorems.hex_55.hex_4c.Thm_Gleason_IsFrameFunction_weight_nonneg
-- name    : Gleason.IsFrameFunction.weight_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:12:55.482925+00:00
-- url     : https://prove2.me/theorems/554c4a94-45e1-4d1d-904f-9254f230cc39
-- title:
--   Is Frame Function: weight nonneg
-- statement:
--   The weight of a nonnegative frame function is nonnegative.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L261-L265
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L261-L265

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

theorem Gleason.IsFrameFunction.weight_nonneg (hf : IsFrameFunction ℝ f W)
    (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u) : 0 ≤ W := by sorry
