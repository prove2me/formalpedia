-- Prove2me | Theorems.hex_8e.hex_4e.Thm_stdSimplexCoordMap_comp_freeCoordSwap
-- name    : stdSimplexCoordMap_comp_freeCoordSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:30.918996+00:00
-- url     : https://prove2.me/theorems/8e4e3082-96c9-43dc-9789-88fb3809d487
-- title:
--   std Simplex Coord Map comp free Coord Swap: std Simplex Coord Map comp free Coord Swap
-- statement:
--   Swapping `i` and `j` in ambient coordinates corresponds to
--   `stdSimplexFreeCoordSwap` in the chart omitting `i`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L344-L368
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L344-L368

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

theorem stdSimplexCoordMap_comp_freeCoordSwap (i j : ι) (hij : i ≠ j) :
    (fun u : ι → R => u ∘ Equiv.swap i j) ∘ stdSimplexCoordMap i =
      stdSimplexCoordMap i ∘ stdSimplexFreeCoordSwap i j hij := by sorry
