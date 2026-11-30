-- Prove2me | Theorems.hex_52.hex_75.Thm_Gleason_eq_of_sphere_quadForm_eq
-- name    : Gleason.eq_of_sphere_quadForm_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:41:12.080721+00:00
-- url     : https://prove2.me/theorems/52753345-8a78-43e2-8656-7789babc5339
-- title:
--   Gleason: eq of sphere quad Form eq
-- statement:
--   **Two Hermitian matrices with the same quadratic form on the unit sphere are equal.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L123-L139
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L123-L139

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

theorem Gleason.eq_of_sphere_quadForm_eq {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian)
    (h : ∀ v : EuclideanSpace ℂ (Fin N), ‖v‖ = 1 →
      (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re = (star (⇑v) ⬝ᵥ (B *ᵥ ⇑v)).re) : A = B := by sorry
