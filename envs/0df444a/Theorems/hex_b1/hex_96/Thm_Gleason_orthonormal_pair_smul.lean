-- Prove2me | Theorems.hex_b1.hex_96.Thm_Gleason_orthonormal_pair_smul
-- name    : Gleason.orthonormal_pair_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:48:04.827592+00:00
-- url     : https://prove2.me/theorems/b1964fb9-1433-4b2f-a7b0-ec808247698e
-- title:
--   Gleason: orthonormal pair smul
-- statement:
--   Rotating the second vector of an orthonormal pair by a phase keeps it orthonormal.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L124-L129
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L124-L129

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

theorem Gleason.orthonormal_pair_smul {x y : EuclideanSpace ℂ (Fin N)} (h : Orthonormal ℂ ![x, y])
    {e : ℂ} (he : ‖e‖ = 1) : Orthonormal ℂ ![x, e • y] := by sorry
