-- Prove2me | Theorems.hex_4b.hex_e0.Thm_DensityHalesJewett_firstFailurePiece_biUnion
-- name    : DensityHalesJewett.firstFailurePiece_biUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:49:51.196323+00:00
-- url     : https://prove2.me/theorems/4be0e6c1-89dd-512e-b026-7dc5d8f71e45
-- title:
--   Density Hales Jewett: first Failure Piece bi Union
-- statement:
--   The first-failure pieces cover the complement of the original intersection.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L401-L433
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L401-L433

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

theorem DensityHalesJewett.firstFailurePiece_biUnion {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    Finset.univ.biUnion (firstFailurePiece C) = (IsInsensitive.intersection C)ᶜ := by sorry
