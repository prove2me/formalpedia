-- Prove2me | Theorems.hex_a1.hex_51.Thm_DensityHalesJewett_Subspace_dens_inter_range_eq_relativeDensity_mul_range
-- name    : DensityHalesJewett.Subspace.dens_inter_range_eq_relativeDensity_mul_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:59:07.263764+00:00
-- url     : https://prove2.me/theorems/a15151e6-c02f-5b2d-9607-ea724ef2264c
-- title:
--   Subspace: dens inter range eq relative Density mul range
-- statement:
--   Intersecting a family with a subspace range factors its ambient density into relative density
--   and range density.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean#L211-L235
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement.lean#L211-L235

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.Subspace.dens_inter_range_eq_relativeDensity_mul_range
    {η α ι : Type*} [Fintype (η → α)] [Fintype (ι → α)]
    [DecidableEq (ι → α)]
    (W : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) :
    ((A ∩ range W).dens : ℝ) =
      (relativeDensity W A : ℝ) * ((range W).dens : ℝ) := by sorry
