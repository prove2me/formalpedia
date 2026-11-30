-- Prove2me | Theorems.hex_9b.hex_60.Thm_Gleason_norm_sq_tangent
-- name    : Gleason.norm_sq_tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:59:33.50074+00:00
-- url     : https://prove2.me/theorems/9b606d07-8541-43fb-badc-785377fa5ccd
-- title:
--   Gleason: norm sq tangent
-- statement:
--   The Gleason construction uses the norm sq tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L248-L250
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L248-L250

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

theorem Gleason.norm_sq_tangent (z : ℂ) : ‖tangent e₁ e₂ z‖ ^ 2 = ‖z‖ ^ 2 := by sorry
