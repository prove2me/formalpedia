-- Prove2me | Theorems.hex_77.hex_ed.Thm_P2M_DensityHalesJewett_Parameters___mono_lowerBound_1fc0855c2a91
-- name    : P2M_DensityHalesJewett_Parameters___mono_lowerBound_1fc0855c2a91
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:40.839129+00:00
-- url     : https://prove2.me/theorems/77ed199b-39aa-59ad-888e-077804338337
-- title:
--   P2 M Density Hales Jewett Parameters   mono lower Bound 1fc0855c2a91: P2 M Density Hales Jewett Parameters   mono lower Bound 1fc0855c2a91
-- statement:
--   The increment parameters can be chosen uniformly above a fixed positive density floor.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L178-L183
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L178-L183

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

theorem P2M_DensityHalesJewett_Parameters___mono_lowerBound_1fc0855c2a91 {k : ℕ} (hk : 2 ≤ k) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    0 < γ k δ₀ ∧ ∀ ρ, δ₀ ≤ ρ → γ k δ₀ ≤ γ k ρ := by sorry

alias «DensityHalesJewett».«Parameters».«γ_mono_lowerBound» := P2M_DensityHalesJewett_Parameters___mono_lowerBound_1fc0855c2a91
