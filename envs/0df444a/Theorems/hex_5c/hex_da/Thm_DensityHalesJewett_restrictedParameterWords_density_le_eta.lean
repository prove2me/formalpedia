-- Prove2me | Theorems.hex_5c.hex_da.Thm_DensityHalesJewett_restrictedParameterWords_density_le_eta
-- name    : DensityHalesJewett.restrictedParameterWords_density_le_eta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:52:11.936139+00:00
-- url     : https://prove2.me/theorems/5cdad49f-1807-57c4-9563-1ec7a8c1e2e5
-- title:
--   Density Hales Jewett: restricted Parameter Words density le eta
-- statement:
--   In a sufficiently large parameter cube, words avoiding the final letter have density at most
--   `η`.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L256-L261
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L256-L261

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.restrictedParameterWords_density_le_eta {k m : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ)
    (hm_large : insensitiveIntersectionDimension k δ ≤ m) :
    ((restrictedParameterWords k m).dens : ℝ) ≤ Parameters.η k δ := by sorry
