-- Prove2me | Theorems.hex_c9.hex_4e.Thm_Gleason_ProjectionPackage_p_rankOne_add_rankOne
-- name    : Gleason.ProjectionPackage.p_rankOne_add_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:20.163378+00:00
-- url     : https://prove2.me/theorems/c94e5a3e-5453-4196-934a-375780099beb
-- title:
--   Projection Package: p rank One add rank One
-- statement:
--   `p (|x⟩⟨x| + |y⟩⟨y|) = f x + f y` for an orthonormal pair.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L195-L199
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L195-L199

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
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.p_rankOne_add_rankOne {x y : EuclideanSpace ℂ (Fin N)} (h : Orthonormal ℂ ![x, y]) :
    OP.p (rankOne x + rankOne y) = OP.frame x + OP.frame y := by sorry
