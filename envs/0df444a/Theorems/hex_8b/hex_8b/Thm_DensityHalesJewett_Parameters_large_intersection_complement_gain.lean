-- Prove2me | Theorems.hex_8b.hex_8b.Thm_DensityHalesJewett_Parameters_large_intersection_complement_gain
-- name    : DensityHalesJewett.Parameters.large_intersection_complement_gain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:46.93072+00:00
-- url     : https://prove2.me/theorems/8b8b18ec-0a4c-509b-9cb3-8e5bfcf09f9c
-- title:
--   Parameters: large intersection complement gain
-- statement:
--   The numerical parameters turn the absolute density left outside a large intersection into
--   the required relative density gain.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L199-L206
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L199-L206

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

theorem DensityHalesJewett.Parameters.large_intersection_complement_gain {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    (δ + 6 * η k δ) * (1 - θ k δ / 4) ≤ δ - 3 * η k δ := by sorry
