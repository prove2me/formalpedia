-- Prove2me | Theorems.hex_5c.hex_15.Thm_P2M_DensityHalesJewett_Parameters___pos_cbbd8dd6ec1a
-- name    : P2M_DensityHalesJewett_Parameters___pos_cbbd8dd6ec1a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:13.529491+00:00
-- url     : https://prove2.me/theorems/5c150973-9e67-408b-9e66-0071c535ad9e
-- title:
--   P2 M Density Hales Jewett Parameters   pos cbbd8dd6ec1a: P2 M Density Hales Jewett Parameters   pos cbbd8dd6ec1a
-- statement:
--   The P2 M Density Hales Jewett Parameters   pos cbbd8dd6ec1a construction uses the P2 M Density Hales Jewett Parameters   pos cbbd8dd6ec1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L125-L131
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L125-L131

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

theorem P2M_DensityHalesJewett_Parameters___pos_cbbd8dd6ec1a {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) : 0 < η k δ := by sorry

alias «DensityHalesJewett».«Parameters».«η_pos» := P2M_DensityHalesJewett_Parameters___pos_cbbd8dd6ec1a
