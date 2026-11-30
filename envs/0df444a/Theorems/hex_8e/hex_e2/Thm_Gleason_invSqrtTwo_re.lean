-- Prove2me | Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
-- name    : Gleason.invSqrtTwo_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:47:22.84268+00:00
-- url     : https://prove2.me/theorems/8ee297ab-d1b9-4c44-8bb3-55bbc6eb4947
-- title:
--   Gleason: inv Sqrt Two re
-- statement:
--   The Gleason construction uses the inv Sqrt Two re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L65-L65
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L65-L65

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

theorem Gleason.invSqrtTwo_re : invSqrtTwo.re = (Real.sqrt 2)⁻¹ := by sorry

attribute [defeq] Gleason.invSqrtTwo_re
