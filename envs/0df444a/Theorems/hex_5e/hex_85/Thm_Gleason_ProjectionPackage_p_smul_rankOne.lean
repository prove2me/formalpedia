-- Prove2me | Theorems.hex_5e.hex_85.Thm_Gleason_ProjectionPackage_p_smul_rankOne
-- name    : Gleason.ProjectionPackage.p_smul_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:46:18.937818+00:00
-- url     : https://prove2.me/theorems/5e85df7f-e0db-4594-a916-b2ad1c2f6c69
-- title:
--   Projection Package: p smul rank One
-- statement:
--   `p (λ • |b⟩⟨b|) = λ · frame b` for `λ ∈ {0, 1}`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L210-L214
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L210-L214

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

theorem Gleason.ProjectionPackage.p_smul_rankOne {l : ℝ} (hl : l = 0 ∨ l = 1) (b : EuclideanSpace ℂ (Fin N)) :
    OP.p (l • rankOne b) = l * OP.frame b := by sorry
