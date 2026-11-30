-- Prove2me | Theorems.hex_c4.hex_1e.Thm_Gleason_rankOne_apply
-- name    : Gleason.rankOne_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:44:57.51971+00:00
-- url     : https://prove2.me/theorems/c41e2944-02ed-4e14-ae04-b40659321ded
-- title:
--   Gleason: rank One apply
-- statement:
--   The Gleason construction uses the rank One apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L116-L117
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L116-L117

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

theorem Gleason.rankOne_apply (v : EuclideanSpace ℂ (Fin N)) (a c : Fin N) :
    rankOne v a c = v a * conj (v c) := by sorry
