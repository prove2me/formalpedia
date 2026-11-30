-- Prove2me | Theorems.hex_d7.hex_45.Thm_Gleason_ProjectionPackage_existsUnique_density_of_frame_quadratic
-- name    : Gleason.ProjectionPackage.existsUnique_density_of_frame_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:46:27.259057+00:00
-- url     : https://prove2.me/theorems/d745a5b9-5b8c-489e-9f84-97c12cc19ad7
-- title:
--   Projection Package: exists Unique density of frame quadratic
-- statement:
--   ★★ **Gleason's conclusion from the quadratic-form hypothesis.** If the frame function of a
--   projection package is the quadratic form of a Hermitian matrix on the unit sphere, then there is
--   a unique density matrix `ρ` with `p P = Re Tr(ρ P)` for every orthogonal projection `P`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L244-L259
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L244-L259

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
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.existsUnique_density_of_frame_quadratic {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian)
    (hf : ∀ v, ‖v‖ = 1 → OP.frame v = (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ P, IsStarProjection P → OP.p P = ((ρ * P).trace).re := by sorry
