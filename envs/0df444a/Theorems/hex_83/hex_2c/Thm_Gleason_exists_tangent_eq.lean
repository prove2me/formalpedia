-- Prove2me | Theorems.hex_83.hex_2c.Thm_Gleason_exists_tangent_eq
-- name    : Gleason.exists_tangent_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:22:43.73268+00:00
-- url     : https://prove2.me/theorems/832c7e21-f881-52c9-9fe8-9b60b9f93c05
-- title:
--   Gleason: exists tangent eq
-- statement:
--   Every tangent vector has a complex coordinate.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L269-L275
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L269-L275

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

theorem Gleason.exists_tangent_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪p, v⟫_ℝ = 0) :
    ∃ z : ℂ, tangent e₁ e₂ z = v := by sorry
