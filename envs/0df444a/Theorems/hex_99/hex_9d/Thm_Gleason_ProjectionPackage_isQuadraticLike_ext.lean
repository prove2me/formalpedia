-- Prove2me | Theorems.hex_99.hex_9d.Thm_Gleason_ProjectionPackage_isQuadraticLike_ext
-- name    : Gleason.ProjectionPackage.isQuadraticLike_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:59:42.697118+00:00
-- url     : https://prove2.me/theorems/999d3eba-c9d4-4d66-a398-d5f18eaf494c
-- title:
--   Projection Package: is Quadratic Like ext
-- statement:
--   **`ext` is quadratic-like:** the four hypotheses of the Jordan–von Neumann engine.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L505-L506
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L505-L506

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

theorem Gleason.ProjectionPackage.isQuadraticLike_ext (hreg : IsRealPlaneRegular OP.frame) : IsQuadraticLike OP.ext := by sorry
