-- Prove2me | Theorems.hex_4f.hex_53.Thm_Gleason_ProjectionPackage_ext_le_normSq
-- name    : Gleason.ProjectionPackage.ext_le_normSq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:19.518918+00:00
-- url     : https://prove2.me/theorems/4f53e988-4934-4b5b-a0bf-13c73af9feb9
-- title:
--   Projection Package: ext le norm Sq
-- statement:
--   The Projection Package construction uses the ext le norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L380-L385
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L380-L385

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

theorem Gleason.ProjectionPackage.ext_le_normSq (v : EuclideanSpace ℂ (Fin N)) : OP.ext v ≤ ‖v‖ ^ 2 := by sorry
