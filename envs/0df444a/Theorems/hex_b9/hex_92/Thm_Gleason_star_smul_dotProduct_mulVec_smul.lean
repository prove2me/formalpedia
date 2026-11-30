-- Prove2me | Theorems.hex_b9.hex_92.Thm_Gleason_star_smul_dotProduct_mulVec_smul
-- name    : Gleason.star_smul_dotProduct_mulVec_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:42:29.444805+00:00
-- url     : https://prove2.me/theorems/b992ae6d-c5b5-48a1-b360-19b4ff89ba3e
-- title:
--   Gleason: star smul dot Product mul Vec smul
-- statement:
--   Scaling the argument of a quadratic form: `⟨c x, A (c x)⟩ = conj c · c · ⟨x, A x⟩`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L57-L61
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L57-L61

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

theorem Gleason.star_smul_dotProduct_mulVec_smul (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (x : Fin N → ℂ) :
    star (c • x) ⬝ᵥ (A *ᵥ (c • x)) = (conj c * c) * (star x ⬝ᵥ (A *ᵥ x)) := by sorry
