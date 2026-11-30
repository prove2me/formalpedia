-- Prove2me | Theorems.hex_77.hex_55.Thm_Gleason_norm_invSqrtTwo
-- name    : Gleason.norm_invSqrtTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:58:29.327808+00:00
-- url     : https://prove2.me/theorems/77559923-da71-461d-bddd-9af175fdbacf
-- title:
--   Gleason: norm inv Sqrt Two
-- statement:
--   The Gleason construction uses the norm inv Sqrt Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L73-L74
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L73-L74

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

theorem Gleason.norm_invSqrtTwo : ‖invSqrtTwo‖ = (Real.sqrt 2)⁻¹ := by sorry
