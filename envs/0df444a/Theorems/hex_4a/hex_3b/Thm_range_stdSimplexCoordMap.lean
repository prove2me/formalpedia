-- Prove2me | Theorems.hex_4a.hex_3b.Thm_range_stdSimplexCoordMap
-- name    : range_stdSimplexCoordMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:06.391858+00:00
-- url     : https://prove2.me/theorems/4a3b86d9-f519-4638-ba29-21c13a1dfaa9
-- title:
--   range std Simplex Coord Map: range std Simplex Coord Map
-- statement:
--   The range of `stdSimplexCoordMap` is the affine hyperplane `stdSimplexAffineSet`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L235-L243
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L235-L243

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity
variable [CommRing R]

theorem range_stdSimplexCoordMap (i : ι) :
    Set.range (stdSimplexCoordMap (R := R) i) = stdSimplexAffineSet := by sorry
