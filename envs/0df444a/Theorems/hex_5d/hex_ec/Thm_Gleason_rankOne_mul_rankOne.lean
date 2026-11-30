-- Prove2me | Theorems.hex_5d.hex_ec.Thm_Gleason_rankOne_mul_rankOne
-- name    : Gleason.rankOne_mul_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:46:54.654418+00:00
-- url     : https://prove2.me/theorems/5dec6959-6061-50fe-802c-21d016049acb
-- title:
--   Gleason: rank One mul rank One
-- statement:
--   `|v⟩⟨v| |w⟩⟨w| = ⟪v, w⟫ |v⟩⟨w|`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L126-L129
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L126-L129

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

theorem Gleason.rankOne_mul_rankOne (v w : EuclideanSpace ℂ (Fin N)) :
    rankOne v * rankOne w = ⟪v, w⟫_ℂ • vecMulVec (⇑v) (star ⇑w) := by sorry
