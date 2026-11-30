-- Prove2me | Theorems.hex_c7.hex_fc.Thm_DensityHalesJewett_restrictedParameterWords_eq_map
-- name    : DensityHalesJewett.restrictedParameterWords_eq_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:49:33.654674+00:00
-- url     : https://prove2.me/theorems/c7fc99e9-50bc-539a-aad1-426713a9eb26
-- title:
--   Density Hales Jewett: restricted Parameter Words eq map
-- statement:
--   The restricted parameter words are exactly the pointwise images of `Fin k`-valued words.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L73-L88
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L73-L88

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

theorem DensityHalesJewett.restrictedParameterWords_eq_map (k m : ℕ) :
    restrictedParameterWords k m =
      Finset.univ.map (Function.Embedding.piCongrRight fun _ : Fin m ↦
        (Fin.castSuccEmb : Fin k ↪ Fin (k + 1))) := by sorry
