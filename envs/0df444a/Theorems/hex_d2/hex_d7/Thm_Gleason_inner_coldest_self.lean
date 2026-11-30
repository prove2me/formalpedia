-- Prove2me | Theorems.hex_d2.hex_d7.Thm_Gleason_inner_coldest_self
-- name    : Gleason.inner_coldest_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:40:52.847955+00:00
-- url     : https://prove2.me/theorems/d2d7e396-d7e2-4acc-ad2a-03fe65750631
-- title:
--   Gleason: inner coldest self
-- statement:
--   The Gleason construction uses the inner coldest self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L89-L93
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L89-L93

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

theorem Gleason.inner_coldest_self (p : EuclideanSpace ℝ (Fin 3)) {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ‖s‖ = 1) : ⟪s, coldest p s⟫_ℝ = 0 := by sorry
