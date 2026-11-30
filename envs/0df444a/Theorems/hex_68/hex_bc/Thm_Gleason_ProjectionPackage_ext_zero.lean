-- Prove2me | Theorems.hex_68.hex_bc.Thm_Gleason_ProjectionPackage_ext_zero
-- name    : Gleason.ProjectionPackage.ext_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:47:43.687294+00:00
-- url     : https://prove2.me/theorems/68bc7cce-be69-4907-a9b0-3c46de9c5f97
-- title:
--   Projection Package: ext zero
-- statement:
--   The Projection Package construction uses the ext zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L348-L348
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L348-L348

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

theorem Gleason.ProjectionPackage.ext_zero : OP.ext 0 = 0 := by sorry
