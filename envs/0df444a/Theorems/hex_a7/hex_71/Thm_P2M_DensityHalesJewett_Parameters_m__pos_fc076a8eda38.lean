-- Prove2me | Theorems.hex_a7.hex_71.Thm_P2M_DensityHalesJewett_Parameters_m__pos_fc076a8eda38
-- name    : P2M_DensityHalesJewett_Parameters_m__pos_fc076a8eda38
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:33.181369+00:00
-- url     : https://prove2.me/theorems/a77115da-33ff-46db-9013-fb165886c197
-- title:
--   P2 M Density Hales Jewett Parameters m  pos fc076a8eda38: P2 M Density Hales Jewett Parameters m  pos fc076a8eda38
-- statement:
--   The P2 M Density Hales Jewett Parameters m  pos fc076a8eda38 construction uses the P2 M Density Hales Jewett Parameters m  pos fc076a8eda38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L35-L38
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L35-L38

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

theorem P2M_DensityHalesJewett_Parameters_m__pos_fc076a8eda38 (k : ℕ) (δ : ℝ) : 0 < m₀ k δ := by sorry

alias «DensityHalesJewett».«Parameters».«m₀_pos» := P2M_DensityHalesJewett_Parameters_m__pos_fc076a8eda38
