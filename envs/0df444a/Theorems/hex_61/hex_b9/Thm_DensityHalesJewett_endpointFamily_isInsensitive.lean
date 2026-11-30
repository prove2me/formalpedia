-- Prove2me | Theorems.hex_61.hex_b9.Thm_DensityHalesJewett_endpointFamily_isInsensitive
-- name    : DensityHalesJewett.endpointFamily_isInsensitive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:51:31.084222+00:00
-- url     : https://prove2.me/theorems/61b99b6e-a508-5124-bce6-2c38466f23f6
-- title:
--   Density Hales Jewett: endpoint Family is Insensitive
-- statement:
--   Each endpoint family is insensitive to interchanging its selected letter with the final
--   letter.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L101-L111
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L101-L111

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

theorem DensityHalesJewett.endpointFamily_isInsensitive {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)) (i : Fin k) :
    IsInsensitive i.castSucc (Fin.last k) (endpointFamily A V i) := by sorry
