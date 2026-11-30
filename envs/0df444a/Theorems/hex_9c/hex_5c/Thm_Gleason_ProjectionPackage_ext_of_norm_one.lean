-- Prove2me | Theorems.hex_9c.hex_5c.Thm_Gleason_ProjectionPackage_ext_of_norm_one
-- name    : Gleason.ProjectionPackage.ext_of_norm_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:56:06.918346+00:00
-- url     : https://prove2.me/theorems/9c5cf25d-2734-59d3-aa65-f98c0990fe30
-- title:
--   Projection Package: ext of norm one
-- statement:
--   The Projection Package construction uses the ext of norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L345-L346
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L345-L346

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

theorem Gleason.ProjectionPackage.ext_of_norm_one {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) : OP.ext v = OP.frame v := by sorry
