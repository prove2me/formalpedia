-- Prove2me | Theorems.hex_7a.hex_a7.Thm_Gleason_rankOne_add_add_rankOne_sub
-- name    : Gleason.rankOne_add_add_rankOne_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:49:50.981394+00:00
-- url     : https://prove2.me/theorems/7aa77d66-74bf-486d-b30a-d6ba518f55b7
-- title:
--   Gleason: rank One add add rank One sub
-- statement:
--   The parallelogram identity for rank-one projectors:
--   `|u+v⟩⟨u+v| + |u−v⟩⟨u−v| = 2 |u⟩⟨u| + 2 |v⟩⟨v|`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L157-L162
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L157-L162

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

theorem Gleason.rankOne_add_add_rankOne_sub (u v : EuclideanSpace ℂ (Fin N)) :
    rankOne (u + v) + rankOne (u - v) = (2 : ℂ) • rankOne u + (2 : ℂ) • rankOne v := by sorry
