-- Prove2me | Theorems.hex_a5.hex_4f.Thm_Gleason_rankOne_mul_self
-- name    : Gleason.rankOne_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:17.497997+00:00
-- url     : https://prove2.me/theorems/a54f4ae6-ac1a-5cea-ae2f-c6cc134064fd
-- title:
--   Gleason: rank One mul self
-- statement:
--   The Gleason construction uses the rank One mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L131-L134
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L131-L134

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

theorem Gleason.rankOne_mul_self {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) :
    rankOne v * rankOne v = rankOne v := by sorry
