-- Prove2me | Theorems.hex_bb.hex_21.Thm_DensityHalesJewett_firstFailurePiece_disjoint_of_lt
-- name    : DensityHalesJewett.firstFailurePiece_disjoint_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:54:45.821429+00:00
-- url     : https://prove2.me/theorems/bb21a89f-f2c5-5abb-b0cc-4d8bb98f8a10
-- title:
--   Density Hales Jewett: first Failure Piece disjoint of lt
-- statement:
--   A first-failure piece is disjoint from every piece at a later index.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L436-L446
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean#L436-L446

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

theorem DensityHalesJewett.firstFailurePiece_disjoint_of_lt {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) {i j : Fin k} (hij : i < j) :
    Disjoint (firstFailurePiece C i : Set X) (firstFailurePiece C j : Set X) := by sorry
