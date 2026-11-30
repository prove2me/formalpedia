-- Prove2me | Theorems.hex_8a.hex_ff.Thm_Gleason_spiral_step
-- name    : Gleason.spiral_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:25:20.66017+00:00
-- url     : https://prove2.me/theorems/8affb824-9e26-5011-9f55-c8227d464bee
-- title:
--   Gleason: spiral step
-- statement:
--   **Each spiral point lies on the descent through the previous one.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L364-L372
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L364-L372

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

theorem Gleason.spiral_step (z₀ : ℂ) {θ : ℝ} (hcos : 0 < Real.cos θ) (k : ℕ) :
    (spiral z₀ θ (k + 1) * conj (spiral z₀ θ k)).re = ‖spiral z₀ θ k‖ ^ 2 := by sorry
