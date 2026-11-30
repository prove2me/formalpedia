-- Prove2me | Theorems.hex_85.hex_cf.Thm_Gleason_ProjectionPackage_p_le_one
-- name    : Gleason.ProjectionPackage.p_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:45.672659+00:00
-- url     : https://prove2.me/theorems/85cf4b00-5df7-5a91-ac8c-58dd4846c62b
-- title:
--   Projection Package: p le one
-- statement:
--   `p P ≤ 1`: `P + (1 − P) = 1` and `p (1 − P) ≥ 0`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L207-L211
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L207-L211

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

theorem Gleason.ProjectionPackage.p_le_one {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) : OP.p P ≤ 1 := by sorry
