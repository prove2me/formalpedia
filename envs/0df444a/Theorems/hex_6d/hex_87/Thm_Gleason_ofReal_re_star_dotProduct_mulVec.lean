-- Prove2me | Theorems.hex_6d.hex_87.Thm_Gleason_ofReal_re_star_dotProduct_mulVec
-- name    : Gleason.ofReal_re_star_dotProduct_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:38:24.630128+00:00
-- url     : https://prove2.me/theorems/6d87b42b-3a0b-44ff-8121-ddbb6b162b10
-- title:
--   Gleason: of Real re star dot Product mul Vec
-- statement:
--   The quadratic form of a Hermitian matrix is its real part.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L69-L71
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L69-L71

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

theorem Gleason.ofReal_re_star_dotProduct_mulVec {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (x : Fin N → ℂ) : (((star x ⬝ᵥ (A *ᵥ x)).re : ℝ) : ℂ) = star x ⬝ᵥ (A *ᵥ x) := by sorry
