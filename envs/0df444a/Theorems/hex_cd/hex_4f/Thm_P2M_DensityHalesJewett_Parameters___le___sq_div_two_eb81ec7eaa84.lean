-- Prove2me | Theorems.hex_cd.hex_4f.Thm_P2M_DensityHalesJewett_Parameters___le___sq_div_two_eb81ec7eaa84
-- name    : P2M_DensityHalesJewett_Parameters___le___sq_div_two_eb81ec7eaa84
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:40.307084+00:00
-- url     : https://prove2.me/theorems/cd4f7a2b-0347-597c-8abf-2c8f9bd41147
-- title:
--   P2 M Density Hales Jewett Parameters   le   sq div two eb81ec7eaa84: P2 M Density Hales Jewett Parameters   le   sq div two eb81ec7eaa84
-- statement:
--   The P2 M Density Hales Jewett Parameters   le   sq div two eb81ec7eaa84 construction uses the P2 M Density Hales Jewett Parameters   le   sq div two eb81ec7eaa84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L169-L171
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L169-L171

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

theorem P2M_DensityHalesJewett_Parameters___le___sq_div_two_eb81ec7eaa84 (k : ℕ) (δ : ℝ) : γ k δ ≤ η k δ ^ 2 / 2 := by sorry

alias «DensityHalesJewett».«Parameters».«γ_le_η_sq_div_two» := P2M_DensityHalesJewett_Parameters___le___sq_div_two_eb81ec7eaa84
