-- Prove2me | Theorems.hex_82.hex_ce.Thm_Gleason_descent_step_ray
-- name    : Gleason.descent_step_ray
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:00:23.799594+00:00
-- url     : https://prove2.me/theorems/82ceaa56-a6f8-4f27-b0ec-d2f0b15f58b9
-- title:
--   Gleason: descent step ray
-- statement:
--   **Two steps along a ray:** from `ρ ζ` to `ζ` (`0 < ρ ≤ 1`) through `ρ ζ (1 + i μ)` with
--   `μ² = 1/ρ − 1`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L293-L313
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L293-L313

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

theorem Gleason.descent_step_ray (ζ : ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ((ρ : ℂ) * ζ * (1 + (Real.sqrt (1 / ρ - 1) : ℂ) * Complex.I) * conj ((ρ : ℂ) * ζ)).re
        = ‖(ρ : ℂ) * ζ‖ ^ 2 ∧
      (ζ * conj ((ρ : ℂ) * ζ * (1 + (Real.sqrt (1 / ρ - 1) : ℂ) * Complex.I))).re
        = ‖(ρ : ℂ) * ζ * (1 + (Real.sqrt (1 / ρ - 1) : ℂ) * Complex.I)‖ ^ 2 := by sorry
