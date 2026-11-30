-- Prove2me | Theorems.hex_76.hex_a4.Thm_Gleason_spiral_succ_mul_conj
-- name    : Gleason.spiral_succ_mul_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:25:14.799272+00:00
-- url     : https://prove2.me/theorems/76a452a9-948f-5925-b6f0-f9fd326b012e
-- title:
--   Gleason: spiral succ mul conj
-- statement:
--   The product `zₖ₊₁ · conj zₖ = ‖z₀‖² (cos θ)⁻⁽²ᵏ⁺¹⁾ e^{iθ}`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L337-L361
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L337-L361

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

theorem Gleason.spiral_succ_mul_conj (z₀ : ℂ) (θ : ℝ) (k : ℕ) :
    spiral z₀ θ (k + 1) * conj (spiral z₀ θ k)
      = ((Complex.normSq z₀ : ℝ) : ℂ) * (((Real.cos θ)⁻¹ : ℝ) : ℂ) ^ (2 * k + 1)
        * Complex.exp ((θ : ℂ) * Complex.I) := by sorry
