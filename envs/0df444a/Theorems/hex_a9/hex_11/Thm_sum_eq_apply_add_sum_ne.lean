-- Prove2me | Theorems.hex_a9.hex_11.Thm_sum_eq_apply_add_sum_ne
-- name    : sum_eq_apply_add_sum_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:09.719095+00:00
-- url     : https://prove2.me/theorems/a911ac7e-1184-4c45-9e7d-5594c185f1a9
-- title:
--   sum eq apply add sum ne: sum eq apply add sum ne
-- statement:
--   Compatibility name for `Fintype.sum_eq_add_sum_subtype_ne`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L63-L66
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean#L63-L66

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

theorem sum_eq_apply_add_sum_ne (u : ι → R) (i : ι) :
    ∑ j, u j = u i + ∑ j : {j : ι // j ≠ i}, u j := by sorry
