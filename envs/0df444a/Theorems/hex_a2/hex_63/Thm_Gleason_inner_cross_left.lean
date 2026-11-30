-- Prove2me | Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
-- name    : Gleason.inner_cross_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:08:23.517336+00:00
-- url     : https://prove2.me/theorems/a263af85-5c68-471d-8ed2-0fdf32223b6a
-- title:
--   Gleason: inner cross left
-- statement:
--   The Gleason construction uses the inner cross left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L67-L68
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L67-L68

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

theorem Gleason.inner_cross_left (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, cross x y⟫_ℝ = 0 := by sorry
