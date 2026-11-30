-- Prove2me | Theorems.hex_66.hex_61.Thm_P2M_DensityHalesJewett_Parameters___mono_8d3684f81348
-- name    : P2M_DensityHalesJewett_Parameters___mono_8d3684f81348
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:29.56551+00:00
-- url     : https://prove2.me/theorems/6661f91c-7300-5b39-a263-ea7f6aa63d67
-- title:
--   P2 M Density Hales Jewett Parameters   mono 8d3684f81348: P2 M Density Hales Jewett Parameters   mono 8d3684f81348
-- statement:
--   The error tolerance is monotone in the density parameter.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L114-L123
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L114-L123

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

theorem P2M_DensityHalesJewett_Parameters___mono_8d3684f81348 {k : ℕ} (hk : 2 ≤ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : η k δ ≤ η k ρ := by sorry

alias «DensityHalesJewett».«Parameters».«η_mono» := P2M_DensityHalesJewett_Parameters___mono_8d3684f81348
