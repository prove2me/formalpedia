-- Prove2me | Theorems.hex_ca.hex_8b.Thm_Gleason_equator_subset_northern
-- name    : Gleason.equator_subset_northern
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:14:23.221902+00:00
-- url     : https://prove2.me/theorems/ca8b5ad1-e8ea-5ea0-a975-f26b1127deb4
-- title:
--   Gleason: equator subset northern
-- statement:
--   The Gleason construction uses the equator subset northern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L86-L87
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L86-L87

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason

theorem Gleason.equator_subset_northern (p : EuclideanSpace ℝ (Fin 3)) : equator p ⊆ northern p := by sorry
