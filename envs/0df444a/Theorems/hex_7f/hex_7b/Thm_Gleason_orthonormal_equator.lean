-- Prove2me | Theorems.hex_7f.hex_7b.Thm_Gleason_orthonormal_equator
-- name    : Gleason.orthonormal_equator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:49:39.079551+00:00
-- url     : https://prove2.me/theorems/7f7b9341-b783-5060-a42d-ae83d9761472
-- title:
--   Gleason: orthonormal equator
-- statement:
--   The "equator" pair `w = (x + y)/√2`, `w' = i (x − y)/√2` of an orthonormal pair.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L132-L151
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L132-L151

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

theorem Gleason.orthonormal_equator {x y : EuclideanSpace ℂ (Fin N)} (h : Orthonormal ℂ ![x, y]) :
    Orthonormal ℂ ![invSqrtTwo • (x + y),
      invSqrtTwo • (Complex.I • (x - y))] := by sorry
