-- Prove2me | Theorems.hex_bb.hex_63.Thm_Gleason_ProjectionPackage_ext_nonneg
-- name    : Gleason.ProjectionPackage.ext_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:14.708305+00:00
-- url     : https://prove2.me/theorems/bb63fc76-4f4d-4b90-9f33-a325310b4c13
-- title:
--   Projection Package: ext nonneg
-- statement:
--   The Projection Package construction uses the ext nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L375-L378
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L375-L378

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

theorem Gleason.ProjectionPackage.ext_nonneg (v : EuclideanSpace ℂ (Fin N)) : 0 ≤ OP.ext v := by sorry
