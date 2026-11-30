-- Prove2me | Theorems.hex_b4.hex_65.Thm_Gleason_sum_rankOne_orthonormalBasis
-- name    : Gleason.sum_rankOne_orthonormalBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:40:34.668782+00:00
-- url     : https://prove2.me/theorems/b4653465-3ebd-4c69-b903-4b973b759bc8
-- title:
--   Gleason: sum rank One orthonormal Basis
-- statement:
--   **Resolution of the identity:** `∑ᵢ |bᵢ⟩⟨bᵢ| = 1` over an orthonormal basis.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L169-L171
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L169-L171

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

theorem Gleason.sum_rankOne_orthonormalBasis (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    ∑ i, rankOne (b i) = 1 := by sorry
