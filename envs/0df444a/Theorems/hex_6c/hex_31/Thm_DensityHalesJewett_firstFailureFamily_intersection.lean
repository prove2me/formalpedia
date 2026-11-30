-- Prove2me | Theorems.hex_6c.hex_31.Thm_DensityHalesJewett_firstFailureFamily_intersection
-- name    : DensityHalesJewett.firstFailureFamily_intersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:54:26.899131+00:00
-- url     : https://prove2.me/theorems/6c31d294-e712-582b-a80f-8de82cf432ed
-- title:
--   Density Hales Jewett: first Failure Family intersection
-- statement:
--   Intersecting the first-failure family recovers its selected piece.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L378-L398
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L378-L398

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

theorem DensityHalesJewett.firstFailureFamily_intersection {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) :
    IsInsensitive.intersection (firstFailureFamily C i) = firstFailurePiece C i := by sorry
