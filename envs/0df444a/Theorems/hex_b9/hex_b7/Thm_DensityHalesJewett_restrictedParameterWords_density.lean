-- Prove2me | Theorems.hex_b9.hex_b7.Thm_DensityHalesJewett_restrictedParameterWords_density
-- name    : DensityHalesJewett.restrictedParameterWords_density
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:51:30.862389+00:00
-- url     : https://prove2.me/theorems/b9b76df4-af42-507a-b6ff-f733b0c9865e
-- title:
--   Density Hales Jewett: restricted Parameter Words density
-- statement:
--   The density of restricted parameter words is the expected power of the alphabet ratio.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L91-L97
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L91-L97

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

theorem DensityHalesJewett.restrictedParameterWords_density (k m : ℕ) :
    ((restrictedParameterWords k m).dens : ℝ) = ((k : ℝ) / (k + 1)) ^ m := by sorry
