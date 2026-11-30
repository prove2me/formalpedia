-- Prove2me | Theorems.hex_4d.hex_3c.Thm_Convexity_StdSimplex_image_coordinates_positiveInterior
-- name    : Convexity.StdSimplex.image_coordinates_positiveInterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:24.507499+00:00
-- url     : https://prove2.me/theorems/4d3c6c11-30b2-51fc-8f50-9476ea3c37a8
-- title:
--   Std Simplex: image coordinates positive Interior
-- statement:
--   The intrinsic interior has exactly the existing ambient positive-coordinate image.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L86-L93
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L86-L93

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]

theorem Convexity.StdSimplex.image_coordinates_positiveInterior :
    coordinates '' positiveInterior (ι := ι) = ProbabilityTheory.stdSimplexInterior := by sorry
