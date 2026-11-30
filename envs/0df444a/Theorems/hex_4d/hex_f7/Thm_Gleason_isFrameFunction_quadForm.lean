-- Prove2me | Theorems.hex_4d.hex_f7.Thm_Gleason_isFrameFunction_quadForm
-- name    : Gleason.isFrameFunction_quadForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:27:21.032029+00:00
-- url     : https://prove2.me/theorems/4df7aef7-2a3f-5db0-b259-4174c5a835fa
-- title:
--   Gleason: is Frame Function quad Form
-- statement:
--   **Every quadratic form is a frame function**, with weight the trace of its matrix
--   (CKM §2, Proposition).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L367-L376
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L367-L376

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

theorem Gleason.isFrameFunction_quadForm (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsFrameFunction ℝ (fun s : EuclideanSpace ℝ (Fin 3) => ⇑s ⬝ᵥ (A *ᵥ ⇑s)) A.trace := by sorry
