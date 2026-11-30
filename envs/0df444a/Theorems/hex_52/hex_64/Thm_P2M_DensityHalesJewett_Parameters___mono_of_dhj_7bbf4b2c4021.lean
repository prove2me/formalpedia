-- Prove2me | Theorems.hex_52.hex_64.Thm_P2M_DensityHalesJewett_Parameters___mono_of_dhj_7bbf4b2c4021
-- name    : P2M_DensityHalesJewett_Parameters___mono_of_dhj_7bbf4b2c4021
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:22.676766+00:00
-- url     : https://prove2.me/theorems/5264983d-49e6-5336-805a-884220cc8452
-- title:
--   P2 M Density Hales Jewett Parameters   mono of dhj 7bbf4b2c4021: P2 M Density Hales Jewett Parameters   mono of dhj 7bbf4b2c4021
-- statement:
--   The threshold is monotone in the density parameter.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L85-L90
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L85-L90

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters

theorem P2M_DensityHalesJewett_Parameters___mono_of_dhj_7bbf4b2c4021 {k : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : θ k δ ≤ θ k ρ := by sorry

alias «DensityHalesJewett».«Parameters».«θ_mono_of_dhj» := P2M_DensityHalesJewett_Parameters___mono_of_dhj_7bbf4b2c4021
