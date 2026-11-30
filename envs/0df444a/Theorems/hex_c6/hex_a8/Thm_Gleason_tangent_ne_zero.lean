-- Prove2me | Theorems.hex_c6.hex_a8.Thm_Gleason_tangent_ne_zero
-- name    : Gleason.tangent_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:00:26.352448+00:00
-- url     : https://prove2.me/theorems/c6a8ee5c-73e0-4814-bd56-6f9d0257531a
-- title:
--   Gleason: tangent ne zero
-- statement:
--   The Gleason construction uses the tangent ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L262-L266
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L262-L266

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

theorem Gleason.tangent_ne_zero {z : ℂ} (hz : z ≠ 0) : tangent e₁ e₂ z ≠ 0 := by sorry
