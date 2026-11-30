-- Prove2me | Theorems.hex_d8.hex_81.Thm_P2M_DensityHalesJewett_Parameters_m__antitone_4403cbb4a0d7
-- name    : P2M_DensityHalesJewett_Parameters_m__antitone_4403cbb4a0d7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:19.909644+00:00
-- url     : https://prove2.me/theorems/d8813191-ef27-5f39-8457-487c5ce4949c
-- title:
--   P2 M Density Hales Jewett Parameters m  antitone 4403cbb4a0d7: P2 M Density Hales Jewett Parameters m  antitone 4403cbb4a0d7
-- statement:
--   The selected dimension is antitone in the density threshold.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L41-L48
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L41-L48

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

theorem P2M_DensityHalesJewett_Parameters_m__antitone_4403cbb4a0d7 {k : ℕ} (hDHJ : HasDensityHJ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : m₀ k ρ ≤ m₀ k δ := by sorry

alias «DensityHalesJewett».«Parameters».«m₀_antitone» := P2M_DensityHalesJewett_Parameters_m__antitone_4403cbb4a0d7
