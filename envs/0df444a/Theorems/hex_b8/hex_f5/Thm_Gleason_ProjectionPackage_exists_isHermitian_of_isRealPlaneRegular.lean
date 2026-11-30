-- Prove2me | Theorems.hex_b8.hex_f5.Thm_Gleason_ProjectionPackage_exists_isHermitian_of_isRealPlaneRegular
-- name    : Gleason.ProjectionPackage.exists_isHermitian_of_isRealPlaneRegular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:02:29.609557+00:00
-- url     : https://prove2.me/theorems/b8f53b0b-c706-4018-b5b3-1b3ae62154f3
-- title:
--   Projection Package: exists is Hermitian of is Real Plane Regular
-- statement:
--   ★ **A3 — the complex reduction.** A frame function that is regular on every completely
--   real plane is the quadratic form of a Hermitian matrix on the unit sphere.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L510-L515
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L510-L515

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

theorem Gleason.ProjectionPackage.exists_isHermitian_of_isRealPlaneRegular (hreg : IsRealPlaneRegular OP.frame) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧
      ∀ v, ‖v‖ = 1 → OP.frame v = (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re := by sorry
