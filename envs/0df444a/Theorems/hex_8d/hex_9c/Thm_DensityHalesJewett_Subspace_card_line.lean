-- Prove2me | Theorems.hex_8d.hex_9c.Thm_DensityHalesJewett_Subspace_card_line
-- name    : DensityHalesJewett.Subspace.card_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:07.570314+00:00
-- url     : https://prove2.me/theorems/8d9cc19a-9cea-437f-8448-0d3d43f26c55
-- title:
--   Subspace: card line
-- statement:
--   The exact number of combinatorial line structures in a nonempty finite-alphabet word cube.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/UniformFibers.lean#L93-L101
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/UniformFibers.lean#L93-L101

module
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Subspace

theorem DensityHalesJewett.Subspace.card_line (k m : ℕ) (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] :
    Fintype.card (Combinatorics.Line (Fin k) (Fin m)) = (k + 1) ^ m - k ^ m := by sorry
