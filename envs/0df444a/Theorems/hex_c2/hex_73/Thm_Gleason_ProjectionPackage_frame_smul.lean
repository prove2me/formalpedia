-- Prove2me | Theorems.hex_c2.hex_73.Thm_Gleason_ProjectionPackage_frame_smul
-- name    : Gleason.ProjectionPackage.frame_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:36:34.297571+00:00
-- url     : https://prove2.me/theorems/c273cc84-5e9e-49ba-982d-c9f00c30225d
-- title:
--   Projection Package: frame smul
-- statement:
--   The frame function is constant on phases.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L249-L251
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L249-L251

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.frame_smul {c : ℂ} (hc : ‖c‖ = 1) (v : EuclideanSpace ℂ (Fin N)) :
    OP.frame (c • v) = OP.frame v := by sorry
