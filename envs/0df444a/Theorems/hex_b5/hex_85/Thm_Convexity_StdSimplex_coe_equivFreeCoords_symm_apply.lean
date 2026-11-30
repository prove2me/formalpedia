-- Prove2me | Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
-- name    : Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:50:39.352253+00:00
-- url     : https://prove2.me/theorems/b5851bb8-8226-54c2-bde0-96f589ed8485
-- title:
--   Std Simplex: coe equiv Free Coords symm apply
-- statement:
--   The inverse of `equivFreeCoords` drops the chosen coordinate from the weight function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L459-L462
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L459-L462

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

theorem Convexity.StdSimplex.coe_equivFreeCoords_symm_apply (i : ι) (s : StdSimplex R ι) :
    ((equivFreeCoords i).symm s : {j : ι // j ≠ i} → R) =
      stdSimplexCoordProj i (fun j ↦ s.weights j) := by sorry

attribute [defeq] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
