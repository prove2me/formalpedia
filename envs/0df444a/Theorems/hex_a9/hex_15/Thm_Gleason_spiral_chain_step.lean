-- Prove2me | Theorems.hex_a9.hex_15.Thm_Gleason_spiral_chain_step
-- name    : Gleason.spiral_chain_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:29:26.478047+00:00
-- url     : https://prove2.me/theorems/a9150214-109d-4863-b2d5-7564a5e5d5e2
-- title:
--   Gleason: spiral chain step
-- statement:
--   The lifted spiral is a descent chain of its own points.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L449-L453
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L449-L453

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
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he

theorem Gleason.spiral_chain_step {z₀ : ℂ} {θ : ℝ} (hz₀ : z₀ ≠ 0) (hcos : 0 < Real.cos θ) (k : ℕ) :
    lift p (tangent e₁ e₂ (spiral z₀ θ (k + 1)))
      ∈ descent p (lift p (tangent e₁ e₂ (spiral z₀ θ k))) := by sorry
