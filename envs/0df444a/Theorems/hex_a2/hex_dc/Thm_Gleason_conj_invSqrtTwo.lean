-- Prove2me | Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
-- name    : Gleason.conj_invSqrtTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:47:26.576317+00:00
-- url     : https://prove2.me/theorems/a2dc5861-b6b6-53cd-8cdb-103ec089e513
-- title:
--   Gleason: conj inv Sqrt Two
-- statement:
--   The Gleason construction uses the conj inv Sqrt Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L67-L67
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L67-L67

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

theorem Gleason.conj_invSqrtTwo : conj invSqrtTwo = invSqrtTwo := by sorry
