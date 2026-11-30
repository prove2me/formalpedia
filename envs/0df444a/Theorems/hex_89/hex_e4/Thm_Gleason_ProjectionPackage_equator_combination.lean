-- Prove2me | Theorems.hex_89.hex_e4.Thm_Gleason_ProjectionPackage_equator_combination
-- name    : Gleason.ProjectionPackage.equator_combination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:28.364807+00:00
-- url     : https://prove2.me/theorems/89e42217-a3f9-4734-8161-99b4a45eda7b
-- title:
--   Projection Package: equator combination
-- statement:
--   The vector identity behind the equator computation: for `z = α + iβ` of modulus one and
--   `e = conj z ^ 2`, `α w + β w' = z • ((x + e y)/√2)`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L219-L237
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L219-L237

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.equator_combination (x y : EuclideanSpace ℂ (Fin N)) {z : ℂ} (hz : ‖z‖ = 1) :
    ((z.re : ℝ) : ℂ) • (invSqrtTwo • (x + y))
        + ((z.im : ℝ) : ℂ) • (invSqrtTwo • (Complex.I • (x - y)))
      = z • (invSqrtTwo • (x + (conj z ^ 2) • y)) := by sorry
