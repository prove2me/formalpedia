-- Prove2me | Theorems.hex_7b.hex_95.Thm_stdSimplexCoordMap_comp_perm
-- name    : stdSimplexCoordMap_comp_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:30.897292+00:00
-- url     : https://prove2.me/theorems/7b95a2c6-7afa-4aea-b42a-2068aa813f50
-- title:
--   std Simplex Coord Map comp perm: std Simplex Coord Map comp perm
-- statement:
--   The coordinate map relates stdSimplexCoordMap (σ i) composed with σ to
--   stdSimplexCoordMap i applied to the permuted free coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L247-L264
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L247-L264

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

theorem stdSimplexCoordMap_comp_perm (i : ι) (σ : Equiv.Perm ι)
    (x : {j : ι // j ≠ σ i} → R) :
  stdSimplexCoordMap (σ i) x ∘ σ =
    stdSimplexCoordMap i (fun ⟨j, hj⟩ ↦
      x ⟨σ j, fun h ↦ hj (σ.injective h)⟩) := by sorry
