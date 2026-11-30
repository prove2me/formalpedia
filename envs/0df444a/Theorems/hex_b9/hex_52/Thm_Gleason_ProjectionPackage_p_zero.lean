-- Prove2me | Theorems.hex_b9.hex_52.Thm_Gleason_ProjectionPackage_p_zero
-- name    : Gleason.ProjectionPackage.p_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:41:19.092969+00:00
-- url     : https://prove2.me/theorems/b952f875-0375-4a02-aaab-a0e2d4ea5435
-- title:
--   Projection Package: p zero
-- statement:
--   `p 0 = 0`: `0 = 0 + 0` with `0 * 0 = 0`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L201-L204
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L201-L204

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

theorem Gleason.ProjectionPackage.p_zero : OP.p 0 = 0 := by sorry
