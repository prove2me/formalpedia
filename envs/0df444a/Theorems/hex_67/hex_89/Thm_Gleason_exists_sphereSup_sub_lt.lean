-- Prove2me | Theorems.hex_67.hex_89.Thm_Gleason_exists_sphereSup_sub_lt
-- name    : Gleason.exists_sphereSup_sub_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:10:43.892601+00:00
-- url     : https://prove2.me/theorems/67890a93-5ab7-4793-8015-86de43336cc0
-- title:
--   Gleason: exists sphere Sup sub lt
-- statement:
--   Values of `f` come within any `δ > 0` of `sphereSup f`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L320-L324
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L320-L324

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem Gleason.exists_sphereSup_sub_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ sphereSup f - δ < f u := by sorry
