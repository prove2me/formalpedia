-- Prove2me | Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
-- name    : Convexity.StdSimplex.weights_equivFreeCoords_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:50:44.269871+00:00
-- url     : https://prove2.me/theorems/4b82fa5c-2a87-43ad-9410-19d094317cd2
-- title:
--   Std Simplex: weights equiv Free Coords apply
-- statement:
--   The weights of the intrinsic simplex point associated to free coordinates are the
--   coordinates reconstructed by `stdSimplexCoordMap`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L453-L456
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L453-L456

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
open Convexity Convexity.StdSimplex
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]

theorem Convexity.StdSimplex.weights_equivFreeCoords_apply (i : ι)
    (x : stdSimplexFreeCoords (R := R) i) (j : ι) :
    (equivFreeCoords i x).weights j = stdSimplexCoordMap i x.1 j := by sorry

attribute [defeq] Convexity.StdSimplex.weights_equivFreeCoords_apply
