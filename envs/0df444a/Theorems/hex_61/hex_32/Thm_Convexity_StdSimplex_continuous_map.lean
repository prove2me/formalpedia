-- Prove2me | Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
-- name    : Convexity.StdSimplex.continuous_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:10:52.212101+00:00
-- url     : https://prove2.me/theorems/6132e08e-b4fb-4af1-b3b7-e59f8e045f06
-- title:
--   Std Simplex: continuous map
-- statement:
--   Aggregation is continuous on finite intrinsic simplices.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L109-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L109-L113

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

theorem Convexity.StdSimplex.continuous_map [TopologicalSpace R] [ContinuousAdd R] (f : ι → κ) :
    Continuous (fun s : StdSimplex R ι => s.map f) := by sorry
