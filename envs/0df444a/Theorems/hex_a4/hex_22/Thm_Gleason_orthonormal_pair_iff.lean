-- Prove2me | Theorems.hex_a4.hex_22.Thm_Gleason_orthonormal_pair_iff
-- name    : Gleason.orthonormal_pair_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:58:20.491141+00:00
-- url     : https://prove2.me/theorems/a4226522-af6b-40a1-81b7-87d3a16e3e10
-- title:
--   Gleason: orthonormal pair iff
-- statement:
--   An orthonormal pair, unpacked.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L100-L121
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L100-L121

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

theorem Gleason.orthonormal_pair_iff {x y : EuclideanSpace ℂ (Fin N)} :
    Orthonormal ℂ ![x, y] ↔ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 := by sorry
