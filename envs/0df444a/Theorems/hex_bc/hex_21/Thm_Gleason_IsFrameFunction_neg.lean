-- Prove2me | Theorems.hex_bc.hex_21.Thm_Gleason_IsFrameFunction_neg
-- name    : Gleason.IsFrameFunction.neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:48:41.031198+00:00
-- url     : https://prove2.me/theorems/bc21b6a3-28db-4964-abcc-8734f5d3b308
-- title:
--   Is Frame Function: neg
-- statement:
--   The Is Frame Function construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L176-L177
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L176-L177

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
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f g : EuclideanSpace 𝕜 (Fin n) → ℝ} {W W' : ℝ}

theorem Gleason.IsFrameFunction.neg (hf : IsFrameFunction 𝕜 f W) : IsFrameFunction 𝕜 (fun s => -f s) (-W) := by sorry
