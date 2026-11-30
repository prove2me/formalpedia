-- Prove2me | Theorems.hex_d1.hex_fc.Thm_Gleason_ofReal_re_trace
-- name    : Gleason.ofReal_re_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:39:46.102787+00:00
-- url     : https://prove2.me/theorems/d1fc74f3-920e-4de3-a894-174050d7e82e
-- title:
--   Gleason: of Real re trace
-- statement:
--   The trace of a Hermitian matrix is real.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L117-L120
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L117-L120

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

theorem Gleason.ofReal_re_trace {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    (((A.trace).re : ℝ) : ℂ) = A.trace := by sorry
