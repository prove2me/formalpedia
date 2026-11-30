-- Prove2me | Theorems.hex_b6.hex_5a.Thm_Gleason_ProjectionPackage_isFrameFunction_frame
-- name    : Gleason.ProjectionPackage.isFrameFunction_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:47:04.570705+00:00
-- url     : https://prove2.me/theorems/b65aca10-bc32-4592-86ae-aa482b3dfc94
-- title:
--   Projection Package: is Frame Function frame
-- statement:
--   **A1, packaged:** `frame` is a complex frame function of weight `1`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L265-L266
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L265-L266

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.isFrameFunction_frame : IsFrameFunction ℂ OP.frame 1 := by sorry
