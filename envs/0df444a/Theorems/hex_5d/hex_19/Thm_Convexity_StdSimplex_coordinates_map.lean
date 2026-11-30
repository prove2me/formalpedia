-- Prove2me | Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
-- name    : Convexity.StdSimplex.coordinates_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:02:42.96833+00:00
-- url     : https://prove2.me/theorems/5d193560-b062-4f0d-b787-240cc971114f
-- title:
--   Std Simplex: coordinates map
-- statement:
--   Intrinsic aggregation is realized by summing ambient coordinates over fibers.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L104-L106
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L104-L106

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity Convexity.StdSimplex
variable {κ : Type*} [Fintype κ]
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

theorem Convexity.StdSimplex.coordinates_map (f : ι → κ) (s : StdSimplex R ι) :
    coordinates (s.map f) = stdSimplexAggregate f (coordinates s) := by sorry
