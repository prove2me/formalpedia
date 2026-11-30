-- Prove2me | Theorems.hex_a3.hex_9b.Thm_Gleason_IsFrameFunction_eq_of_triple
-- name    : Gleason.IsFrameFunction.eq_of_triple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:18:15.331638+00:00
-- url     : https://prove2.me/theorems/a39befdf-e922-4bc7-866a-c505c8d450ea
-- title:
--   Is Frame Function: eq of triple
-- statement:
--   The frame identity, unfolded: `f p + f q + f r = W`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L195-L198
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L195-L198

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

theorem Gleason.IsFrameFunction.eq_of_triple (hf : IsFrameFunction ℝ f W) {p q r : EuclideanSpace ℝ (Fin 3)}
    (h : Orthonormal ℝ ![p, q, r]) : f p + f q + f r = W := by sorry
