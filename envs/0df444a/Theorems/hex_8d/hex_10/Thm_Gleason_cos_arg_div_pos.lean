-- Prove2me | Theorems.hex_8d.hex_10.Thm_Gleason_cos_arg_div_pos
-- name    : Gleason.cos_arg_div_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:26:52.291477+00:00
-- url     : https://prove2.me/theorems/8d10871b-e160-5e61-b41e-39cb558078fe
-- title:
--   Gleason: cos arg div pos
-- statement:
--   `cos θ > 0` for `θ = arg u / n`, `n ≥ 3`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L387-L397
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L387-L397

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

theorem Gleason.cos_arg_div_pos (u : ℂ) {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Complex.arg u / n) := by sorry
