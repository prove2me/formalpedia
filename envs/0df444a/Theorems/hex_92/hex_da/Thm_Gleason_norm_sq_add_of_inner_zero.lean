-- Prove2me | Theorems.hex_92.hex_da.Thm_Gleason_norm_sq_add_of_inner_zero
-- name    : Gleason.norm_sq_add_of_inner_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:18:23.360903+00:00
-- url     : https://prove2.me/theorems/92daa42a-3e73-4bd7-8954-dd6459944051
-- title:
--   Gleason: norm sq add of inner zero
-- statement:
--   The Gleason construction uses the norm sq add of inner zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L119-L121
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L119-L121

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p v w : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.norm_sq_add_of_inner_zero (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) :
    ‖p + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by sorry
