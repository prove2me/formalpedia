-- Prove2me | Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
-- name    : stdSimplexCoordMap_mem_stdSimplex_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:02:47.002825+00:00
-- url     : https://prove2.me/theorems/c8b453ae-276c-4692-9657-13a50b0c0f10
-- title:
--   std Simplex Coord Map mem std Simplex iff: std Simplex Coord Map mem std Simplex iff
-- statement:
--   Pointwise form of `preimage_stdSimplexCoordMap`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L76-L80
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L76-L80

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
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]

theorem stdSimplexCoordMap_mem_stdSimplex_iff
    (i : ι) (x : {j : ι // j ≠ i} → R) :
    stdSimplexCoordMap i x ∈ Convexity.StdSimplex.coordinateSet R ι ↔ x ∈ stdSimplexFreeCoords i := by sorry
