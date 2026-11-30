-- Prove2me | Theorems.hex_58.hex_15.Thm_Gleason_ProjectionPackage_isRealPlaneRegular_of_triples
-- name    : Gleason.ProjectionPackage.isRealPlaneRegular_of_triples
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:04:51.414071+00:00
-- url     : https://prove2.me/theorems/5815c086-47c5-5c0b-8ce9-c5470671b551
-- title:
--   Projection Package: is Real Plane Regular of triples
-- statement:
--   **The bridge from Gleason's core lemma to the plane hypothesis.** If, for every
--   complex-orthonormal triple `e`, the restriction of the frame function to the completely real
--   `3`-space of `e` is a symmetric quadratic form on the sphere of `ℝ³`, then the frame function is
--   regular on every completely real plane (`N ≥ 3`).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L588-L622
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L588-L622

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

theorem Gleason.ProjectionPackage.isRealPlaneRegular_of_triples (hN : 3 ≤ N)
    (h : ∀ e : Fin 3 → EuclideanSpace ℂ (Fin N), Orthonormal ℂ e →
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → OP.realRestrict e x = ⇑x ⬝ᵥ (A *ᵥ ⇑x)) :
    IsRealPlaneRegular OP.frame := by sorry
