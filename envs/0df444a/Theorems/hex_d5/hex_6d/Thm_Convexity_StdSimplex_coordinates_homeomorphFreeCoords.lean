-- Prove2me | Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
-- name    : Convexity.StdSimplex.coordinates_homeomorphFreeCoords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:02:42.127906+00:00
-- url     : https://prove2.me/theorems/d56db496-d6ce-4253-9995-aefa21b25c27
-- title:
--   Std Simplex: coordinates homeomorph Free Coords
-- statement:
--   The Std Simplex construction uses the coordinates homeomorph Free Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L134-L136
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L134-L136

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

theorem Convexity.StdSimplex.coordinates_homeomorphFreeCoords (i : ι)
    (x : stdSimplexFreeCoords (R := ℝ) i) :
    coordinates (homeomorphFreeCoords i x) = stdSimplexCoordMap i x.1 := by sorry

attribute [defeq] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
