-- Prove2me | Theorems.hex_62.hex_58.Thm_Gleason_latitude_lift_lt_iff
-- name    : Gleason.latitude_lift_lt_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:19:15.519242+00:00
-- url     : https://prove2.me/theorems/62585fac-45a2-5c24-aaa7-3dc83a4516b3
-- title:
--   Gleason: latitude lift lt iff
-- statement:
--   Latitudes of lifts compare inversely to the norms of the tangent vectors.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L156-L161
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L156-L161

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

theorem Gleason.latitude_lift_lt_iff (hp : ‖p‖ = 1) (hv : ⟪p, v⟫_ℝ = 0) (hw : ⟪p, w⟫_ℝ = 0) :
    latitude p (lift p w) < latitude p (lift p v) ↔ ‖v‖ < ‖w‖ := by sorry
