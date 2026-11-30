-- Prove2me | Theorems.hex_83.hex_2e.Thm_Gleason_posSemidef_of_sphere_nonneg
-- name    : Gleason.posSemidef_of_sphere_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:39:09.926711+00:00
-- url     : https://prove2.me/theorems/832e47b7-5682-4ea1-814e-ad2420c47b44
-- title:
--   Gleason: pos Semidef of sphere nonneg
-- statement:
--   **A Hermitian matrix with nonnegative quadratic form on the unit sphere is positive
--   semidefinite.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L91-L102
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L91-L102

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}

theorem Gleason.posSemidef_of_sphere_nonneg {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (h : ∀ v : EuclideanSpace ℂ (Fin N), ‖v‖ = 1 → 0 ≤ (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re) :
    A.PosSemidef := by sorry
