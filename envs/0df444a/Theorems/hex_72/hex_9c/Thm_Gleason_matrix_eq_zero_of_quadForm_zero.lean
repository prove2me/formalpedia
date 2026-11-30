-- Prove2me | Theorems.hex_72.hex_9c.Thm_Gleason_matrix_eq_zero_of_quadForm_zero
-- name    : Gleason.matrix_eq_zero_of_quadForm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:59.440317+00:00
-- url     : https://prove2.me/theorems/729ce437-f479-4f99-8549-018415668a9f
-- title:
--   Gleason: matrix eq zero of quad Form zero
-- statement:
--   **A complex matrix is determined by its quadratic form.** If `star x ⬝ᵥ (D *ᵥ x) = 0` for
--   every `x`, then `D = 0`: over `ℂ` the diagonal of a sesquilinear form recovers the whole form by
--   polarisation.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L432-L453
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L432-L453

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}

theorem Gleason.matrix_eq_zero_of_quadForm_zero {D : Matrix (Fin N) (Fin N) ℂ}
    (hQ : ∀ x : Fin N → ℂ, star x ⬝ᵥ (D *ᵥ x) = 0) : D = 0 := by sorry
