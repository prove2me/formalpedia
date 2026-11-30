-- Prove2me | Theorems.hex_48.hex_ef.Thm_DensityHalesJewett_insensitiveIntersectionDimension_spec
-- name    : DensityHalesJewett.insensitiveIntersectionDimension_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:51:15.547299+00:00
-- url     : https://prove2.me/theorems/48ef466b-4302-54a0-bbcd-d45ab9d473c5
-- title:
--   Density Hales Jewett: insensitive Intersection Dimension spec
-- statement:
--   Above the selected dimension, the restricted-alphabet proportion is at most the error
--   tolerance.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L46-L53
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L46-L53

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

theorem DensityHalesJewett.insensitiveIntersectionDimension_spec {k m : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hm : insensitiveIntersectionDimension k δ ≤ m) :
    ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k δ := by sorry
