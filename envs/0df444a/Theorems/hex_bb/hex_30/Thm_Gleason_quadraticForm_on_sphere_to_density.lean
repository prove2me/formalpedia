-- Prove2me | Theorems.hex_bb.hex_30.Thm_Gleason_quadraticForm_on_sphere_to_density
-- name    : Gleason.quadraticForm_on_sphere_to_density
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:42:56.631309+00:00
-- url     : https://prove2.me/theorems/bb30e594-0f9d-5d82-80a7-c174aa20d4e7
-- title:
--   Gleason: quadratic Form on sphere to density
-- statement:
--   ★ **From a quadratic form on the sphere to a density matrix.** If `f v = Re ⟪v, A v⟫` for
--   every unit `v`, with `A` Hermitian, `f ≥ 0` on the sphere and `∑ᵢ f eᵢ = 1` over the standard
--   basis, then `A` is positive semidefinite with unit trace, and it is the only Hermitian matrix
--   whose quadratic form on the sphere is `f`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L145-L160
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L145-L160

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

theorem Gleason.quadraticForm_on_sphere_to_density {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {f : EuclideanSpace ℂ (Fin N) → ℝ}
    (hf : ∀ v, ‖v‖ = 1 → f v = (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re)
    (h0 : ∀ v, ‖v‖ = 1 → 0 ≤ f v) (h1 : ∑ i, f (EuclideanSpace.single i (1 : ℂ)) = 1) :
    A.PosSemidef ∧ A.trace = 1 ∧ ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      (∀ v, ‖v‖ = 1 → f v = (star (⇑v) ⬝ᵥ (B *ᵥ ⇑v)).re) → B = A := by sorry
