-- Prove2me | Theorems.hex_5a.hex_5d.Thm_P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4
-- name    : P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:08.787639+00:00
-- url     : https://prove2.me/theorems/5a5d7cef-0d0a-574a-b046-add36314ceb6
-- title:
--   P2 M Density Hales Jewett Parameters   pos 23b606dc2fe4: P2 M Density Hales Jewett Parameters   pos 23b606dc2fe4
-- statement:
--   The P2 M Density Hales Jewett Parameters   pos 23b606dc2fe4 construction uses the P2 M Density Hales Jewett Parameters   pos 23b606dc2fe4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L105-L107
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L105-L107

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

theorem P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4 {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) : 0 < θ k δ := by sorry

alias «DensityHalesJewett».«Parameters».«θ_pos» := P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4
