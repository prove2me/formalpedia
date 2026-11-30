-- Prove2me | Theorems.hex_9c.hex_f1.Thm_Gleason_norm_eq_one_of_inner_self
-- name    : Gleason.norm_eq_one_of_inner_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:46:41.804793+00:00
-- url     : https://prove2.me/theorems/9cf117e1-e7df-43dd-8fe9-8e5eee915992
-- title:
--   Gleason: norm eq one of inner self
-- statement:
--   A vector with `⟪v, v⟫ = 1` is a unit vector.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L93-L97
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L93-L97

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}

theorem Gleason.norm_eq_one_of_inner_self {v : EuclideanSpace ℂ (Fin N)} (h : ⟪v, v⟫_ℂ = 1) : ‖v‖ = 1 := by sorry
