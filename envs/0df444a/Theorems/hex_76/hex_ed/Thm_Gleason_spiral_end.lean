-- Prove2me | Theorems.hex_76.hex_ed.Thm_Gleason_spiral_end
-- name    : Gleason.spiral_end
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:26:35.134718+00:00
-- url     : https://prove2.me/theorems/76ed7375-3d99-4e58-aaf6-ac1ff575dd50
-- title:
--   Gleason: spiral end
-- statement:
--   The spiral's endpoint when the angle is `arg u / n`: `zₙ = z₀ (cos θ)⁻ⁿ u`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L375-L384
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L375-L384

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

theorem Gleason.spiral_end {z₀ u : ℂ} (hu : ‖u‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    spiral z₀ (Complex.arg u / n) n
      = z₀ * (((Real.cos (Complex.arg u / n))⁻¹ : ℝ) : ℂ) ^ n * u := by sorry
