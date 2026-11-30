-- Prove2me | Theorems.hex_52.hex_7a.Thm_Gleason_colMatrix_mulVec
-- name    : Gleason.colMatrix_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:43:53.34169+00:00
-- url     : https://prove2.me/theorems/527a4e2a-b723-48c3-8b36-fc5bb06ca019
-- title:
--   Gleason: col Matrix mul Vec
-- statement:
--   `E *ᵥ c = ∑ᵢ cᵢ • eᵢ`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L95-L98
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L95-L98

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
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}

theorem Gleason.colMatrix_mulVec (e : Fin k → EuclideanSpace 𝕜 (Fin N)) (c : Fin k → 𝕜) :
    colMatrix e *ᵥ c = ⇑(∑ i, c i • e i) := by sorry
