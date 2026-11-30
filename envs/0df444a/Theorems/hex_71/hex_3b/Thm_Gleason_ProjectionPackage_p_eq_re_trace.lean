-- Prove2me | Theorems.hex_71.hex_3b.Thm_Gleason_ProjectionPackage_p_eq_re_trace
-- name    : Gleason.ProjectionPackage.p_eq_re_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:46:19.376527+00:00
-- url     : https://prove2.me/theorems/713b8a2e-c760-43d4-8ab7-63badde2fab6
-- title:
--   Projection Package: p eq re trace
-- statement:
--   **The projection descent.** If the frame function is the quadratic form of a matrix `A` on
--   the unit sphere, then `p P = Re Tr(A P)` for every orthogonal projection `P`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L218-L239
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L218-L239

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

theorem Gleason.ProjectionPackage.p_eq_re_trace {A : Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ v, ‖v‖ = 1 → OP.frame v = (star (⇑v) ⬝ᵥ (A *ᵥ ⇑v)).re)
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) :
    OP.p P = ((A * P).trace).re := by sorry
